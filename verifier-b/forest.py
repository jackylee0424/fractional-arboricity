"""Maximum induced forest by connectivity DP on a vertex-separation ordering."""
from itertools import combinations

from planarity import components


def bfs_order(adj, part):
    # Try breadth-first layer orders from all roots, minimizing peak frontier.
    best = None
    for root in sorted(part):
        order = [root]
        unseen = part - {root}
        active = set()
        widths = []
        for v in order:
            new = adj[v] & unseen
            unseen -= new
            order.extend(sorted(new, key=lambda w: (len(adj[w]), w)))
        unseen = set(part)
        for v in order:
            unseen.remove(v)
            active.add(v)
            active = {u for u in active if adj[u] & unseen}
            widths.append(len(active))
        score = (max(widths), sum(widths), order)
        if best is None or score < best:
            best = score
    return best[2]


def width_score(adj, order):
    unseen = set(order)
    active = set()
    widths = []
    for v in order:
        unseen.remove(v)
        active.add(v)
        active = {u for u in active if adj[u] & unseen}
        widths.append(len(active))
    return max(widths), sum(widths)


def order_for(adj, part):
    baseline = bfs_order(adj, part)
    if len(part) <= 12:
        return baseline
    # Put a balanced separator first, then finish each component before
    # opening the next. The existing partition DP carries hub connectivity.
    best = None
    vertices = sorted(part)
    for size in (1, 2):
        for cut in combinations(vertices, size):
            pieces = list(components(adj, part.difference(cut)))
            if len(pieces) < 2:
                continue
            largest = max(map(len, pieces))
            score = (largest + size, size, cut)
            if best is None or score < best[0]:
                best = (score, cut, pieces)
    if best is None:
        return baseline
    _, cut, pieces = best
    candidate = list(cut)
    for piece in pieces:
        candidate.extend(order_for(adj, piece))
    return min((baseline, candidate), key=lambda order: width_score(adj, order))


def maximum(adj, weights):
    neighbors = [sum(1 << w for w in row) for row in adj]
    value = mask = 0
    for part in components(adj, range(len(adj))):
        order = order_for(adj, part)
        position = {v: i for i, v in enumerate(order)}
        forget = [0] * len(order)
        for v in order:
            last = max([position[v]] + [position[w] for w in adj[v]])
            forget[last] |= 1 << v
        states = {(): (0, 0)}
        for i, v in enumerate(order):
            bit = 1 << v
            keep = ~forget[i]
            following = {}
            for blocks, record in states.items():
                # A block represents one entire forest component, restricted
                # to vertices still incident to a future edge.
                skipped = tuple(sorted(b & keep for b in blocks if b & keep))
                if skipped not in following or record > following[skipped]:
                    following[skipped] = record
                merged = bit
                separate = []
                for b in blocks:
                    hits = b & neighbors[v]
                    if hits & (hits-1):
                        break  # two neighbors already joined by a path
                    if hits:
                        merged |= b
                    elif b & keep:
                        separate.append(b & keep)
                else:
                    if merged & keep:
                        separate.append(merged & keep)
                    key = tuple(sorted(separate))
                    candidate = (record[0] + weights[v], record[1] | bit)
                    if key not in following or candidate > following[key]:
                        following[key] = candidate
            states = following
        score, chosen = states[()]
        mask |= chosen
        value += score
    forest = [v for v in range(len(adj)) if mask >> v & 1]
    for part in components(adj, forest):
        if sum(len(adj[v] & part) for v in part) != 2*(len(part)-1):
            raise RuntimeError("cyclic maximizing set")
    if sum(weights[v] for v in forest) != value:
        raise RuntimeError("incorrect maximizing weight")
    return value, forest
