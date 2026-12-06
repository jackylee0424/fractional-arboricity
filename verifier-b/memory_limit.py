"""Process-wide allocation ceiling for the verifier CLI."""
import ctypes
import sys

LIMIT = 7_000_000_000


def install():
    if sys.platform != "win32":
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        cap = min(x for x in (LIMIT, soft, hard) if x != resource.RLIM_INFINITY)
        resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
        return

    # JOBOBJECT_EXTENDED_LIMIT_INFORMATION, using native pointer alignment.
    from ctypes import wintypes as w
    size = ctypes.c_size_t

    class Basic(ctypes.Structure):
        _fields_ = [("process_time", ctypes.c_longlong), ("job_time", ctypes.c_longlong),
                    ("flags", w.DWORD), ("min_ws", size), ("max_ws", size),
                    ("processes", w.DWORD), ("affinity", size), ("priority", w.DWORD),
                    ("scheduling", w.DWORD)]

    class Extended(ctypes.Structure):
        _fields_ = [("basic", Basic), ("io", ctypes.c_ulonglong * 6),
                    ("process_memory", size), ("job_memory", size),
                    ("peak_process", size), ("peak_job", size)]

    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    kernel.CreateJobObjectW.argtypes = [w.LPVOID, w.LPCWSTR]
    kernel.CreateJobObjectW.restype = w.HANDLE
    kernel.SetInformationJobObject.argtypes = [w.HANDLE, ctypes.c_int, w.LPVOID, w.DWORD]
    kernel.AssignProcessToJobObject.argtypes = [w.HANDLE, w.HANDLE]
    job = kernel.CreateJobObjectW(None, None)
    info = Extended()
    info.basic.flags = 0x100  # JOB_OBJECT_LIMIT_PROCESS_MEMORY
    info.process_memory = LIMIT
    if not (job and kernel.SetInformationJobObject(job, 9, ctypes.byref(info), ctypes.sizeof(info))
            and kernel.AssignProcessToJobObject(job, w.HANDLE(-1))):
        raise ctypes.WinError(ctypes.get_last_error())
    # Keep the job handle open for the process lifetime.
