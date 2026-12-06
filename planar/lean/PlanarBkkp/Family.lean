import PlanarBkkp.HostCert
import PlanarBkkp.FamilyData
import PlanarBkkp.Lower
import PlanarBkkp.Conj

/-!
# Milestone 3: the bipyramid chain `G_j` and `sup va_f ≥ 44/21` over planar graphs

The family of `planar/PROOF.md` §1–5, built with the edge-gluing calculus of
`Glue.lean` (profiles) and `GlueDraw.lean` (drawings):

* `gW`: NPPZ's gadget `W` (host `W`, nothing glued; weights `1` on the 8 inner vertices);
  profile `(Z, U, V, C) = (5, 4, 4, 2)`.
* `gQ`: the pentagonal bipyramid with terminals on the rim edge `01`, a copy of `W` glued on each
  of the other four rim edges; inner weights `(5, 5, 5, 3, 3)` (rim `2, 3, 4`, poles `p, q`);
  profile `(29, 25, 25, 22)`.
* `gB 0`: the bipyramid with a copy of `gQ` glued on each spoke `q2, q3, q4`; inner weights
  `(5, 5, 5, 2, 13)`; profile `89 + (3, 1, 1, 0)`.
* `gB (j + 1)`: the bipyramid with a copy of `gB j` on each spoke; inner weights
  `(3, 3, 3, 2, 7)`; profile `sB (j + 1) + (3, 1, 1, 0)` with `sB (j + 1) = 3 sB j + 11`.

The terminals have weight `0`, so every acyclic set of `gB j` has weight `≤ sB j + 3`, while the
total weight is `NB j` (`NB 0 = 189`, `NB (j + 1) = 3 NB j + 18`). Weak duality gives
`va_f (gB j) ≥ NB j / (sB j + 3)`, and `44 (sB j + 3) = 21 NB j + 79`, so the bound is
`44/21 - 79 / (21 (sB j + 3)) → 44/21`.

Each host step is a kernel-checked certificate: the host enumeration (with the child's
profile as a table; `glue_prof_off`) and the host drawing with its lenses (`hostDraw_of_cert`),
whence the drawing of `gB j` by induction (`glue_good`).

Only the easy direction of gluing is used (the restriction of a forest to a piece is a
forest), so the profiles are upper bounds; that is all the lower bound on `va_f` needs.
-/

namespace Bkkp.Pl.Fam

open Bkkp Finset

/-! ## The dummy child (for hosts with nothing glued) -/

/-- `K₂` on the terminals. -/
def gT : SimpleGraph (Bool ⊕ Empty) := ⊤

noncomputable def pT : Bool ⊕ Empty → ℝ × ℝ := Sum.elim term Empty.elim

theorem goodT : GoodD gT pT := by
  refine ⟨⟨?_, ?_, ?_⟩, fun b => rfl, fun c => c.elim, by simp [gT]⟩
  · rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) h
    exact congrArg Sum.inl (term_injective h)
  · rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) (c | ⟨⟨⟩⟩) hab hca hcb
    exfalso
    simp only [gT, SimpleGraph.top_adj, ne_eq, Sum.inl.injEq] at hab hca hcb
    cases a <;> cases b <;> cases c <;> simp_all
  · rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) (c | ⟨⟨⟩⟩) (d | ⟨⟨⟩⟩) hab hcd hne
    refine absurd ?_ hne
    simp only [gT, SimpleGraph.top_adj, ne_eq, Sum.inl.injEq] at hab hcd
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact Sym2.eq_swap | simp_all

theorem profT (P : Bool → Bool → ℕ) : ProfA gT (fun c : Empty => c.elim) P := by
  intro S _
  simp

/-- Profiles are monotone in the table. -/
theorem ProfA.mono {C : Type} [Fintype C] [DecidableEq C] {G : SimpleGraph (Bool ⊕ C)}
    {w : C → ℕ} {P P' : Bool → Bool → ℕ} (h : ProfA G w P) (hle : ∀ b0 b1, P b0 b1 ≤ P' b0 b1) :
    ProfA G w P' :=
  fun S hS => (h S hS).trans (hle _ _)

/-! ## Hosts -/

/-- The host `W` (terminals `0 = u`, `1 = v`). -/
abbrev HW : SimpleGraph (Fin (8 + 2)) := gOf (8 + 2) edgesW

/-- The pentagonal bipyramid (terminals `0, 1` on the rim). -/
abbrev HB : SimpleGraph (Fin (5 + 2)) := gOf (5 + 2) edgesB

def heW : Fin 0 → Fin (8 + 2) × Fin (8 + 2) := fun e => e.elim0

/-- The four rim edges other than `01`. -/
def heQ : Fin 4 → Fin (5 + 2) × Fin (5 + 2) := ![(1, 2), (2, 3), (3, 4), (4, 0)]

/-- The three spokes `q2, q3, q4`. -/
def heB : Fin 3 → Fin (5 + 2) × Fin (5 + 2) := ![(6, 2), (6, 3), (6, 4)]

theorem heQ_ne : ∀ e, (heQ e).1 ≠ (heQ e).2 := by decide
theorem heB_ne : ∀ e, (heB e).1 ≠ (heB e).2 := by decide

/-! ## Vertex types, graphs, weights -/

abbrev VW : Type := GlueV 8 0 Empty
abbrev VQ : Type := GlueV 5 4 VW

/-- Inner vertices of `G_j`. -/
def VB : ℕ → Type
  | 0 => GlueV 5 3 VQ
  | j + 1 => GlueV 5 3 (VB j)

instance instFintypeVB : ∀ j, Fintype (VB j)
  | 0 => inferInstanceAs (Fintype (GlueV 5 3 VQ))
  | j + 1 => by
      letI := instFintypeVB j
      exact inferInstanceAs (Fintype (GlueV 5 3 (VB j)))

instance instDecEqVB : ∀ j, DecidableEq (VB j)
  | 0 => inferInstanceAs (DecidableEq (GlueV 5 3 VQ))
  | j + 1 => by
      letI := instDecEqVB j
      exact inferInstanceAs (DecidableEq (GlueV 5 3 (VB j)))

def gW : SimpleGraph (Bool ⊕ VW) := glue HW heW gT
def gQ : SimpleGraph (Bool ⊕ VQ) := glue HB heQ gW

/-- **The chain `G_j`.** -/
def gB : ∀ j, SimpleGraph (Bool ⊕ VB j)
  | 0 => glue HB heB gQ
  | j + 1 => glue (C := VB j) HB heB (gB j)

def wW : VW → ℕ := glueW (r := 0) (fun i : Fin 8 => wOf wtsW (i.val + 2)) (fun c : Empty => c.elim)
def wQ : VQ → ℕ := glueW (r := 4) (fun i : Fin 5 => wOf wtsQ (i.val + 2)) wW

def wB : ∀ j, VB j → ℕ
  | 0 => glueW (r := 3) (fun i : Fin 5 => wOf wtsB0 (i.val + 2)) wQ
  | j + 1 => glueW (r := 3) (C := VB j) (fun i : Fin 5 => wOf wtsBs (i.val + 2)) (wB j)

/-- The constant of the profile of `G_j`. -/
def sB : ℕ → ℕ
  | 0 => 89
  | j + 1 => 3 * sB j + 11

/-- The total weight of `G_j`. -/
def NB : ℕ → ℕ
  | 0 => 189
  | j + 1 => 3 * NB j + 18

/-! ## Profiles -/

theorem profW : ProfA gW wW (fun b0 b1 => 0 + tabAt [5, 4, 4, 2] (idx b0 b1)) := by
  have h := glue_prof_off (m := 8) (r := 0) edgesW wtsW heW (fun e => e.elim0) gT
    (fun c : Empty => c.elim) 0 [0, 0, 0, 0] [5, 4, 4, 2] ordW (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (profT _)
  exact ProfA.mono h fun _ _ => by simp

theorem profQ : ProfA gQ wQ (fun b0 b1 => 0 + tabAt [29, 25, 25, 22] (idx b0 b1)) := by
  have h := glue_prof_off (m := 5) (r := 4) edgesB wtsQ heQ heQ_ne gW wW 0 [5, 4, 4, 2]
    [29, 25, 25, 22] ordQ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) profW
  exact ProfA.mono h fun _ _ => by simp

theorem profB : ∀ j, ProfA (gB j) (wB j) (fun b0 b1 => sB j + tabAt [3, 1, 1, 0] (idx b0 b1))
  | 0 => by
    have h := glue_prof_off (m := 5) (r := 3) edgesB wtsB0 heB heB_ne gQ wQ 0 [29, 25, 25, 22]
      [92, 90, 90, 89] ordB0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) profQ
    exact ProfA.mono h (by decide)
  | j + 1 => by
    have h := glue_prof_off (m := 5) (r := 3) (C := VB j) edgesB wtsBs heB heB_ne (gB j) (wB j)
      (sB j) [3, 1, 1, 0] [14, 12, 12, 11] ordBs (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (profB j)
    refine ProfA.mono h fun b0 b1 => ?_
    show 3 * sB j + tabAt [14, 12, 12, 11] (idx b0 b1) ≤ (3 * sB j + 11) + tabAt [3, 1, 1, 0] (idx b0 b1)
    cases b0 <;> cases b1
    · show 3 * sB j + 14 ≤ 3 * sB j + 11 + 3; omega
    · show 3 * sB j + 12 ≤ 3 * sB j + 11 + 1; omega
    · show 3 * sB j + 12 ≤ 3 * sB j + 11 + 1; omega
    · show 3 * sB j + 11 ≤ 3 * sB j + 11 + 0; omega

/-! ## Totals and vertex counts -/

theorem tot_W : ∑ v : VW, wW v = 8 := by
  have h := sum_glueW (m := 8) (r := 0) (fun i : Fin 8 => wOf wtsW (i.val + 2))
    (fun c : Empty => c.elim)
  have h8 : ∑ i : Fin 8, wOf wtsW (i.val + 2) = 8 := by decide
  rw [h8] at h
  simpa using h

theorem tot_Q : ∑ v : VQ, wQ v = 53 := by
  have h := sum_glueW (m := 5) (r := 4) (fun i : Fin 5 => wOf wtsQ (i.val + 2)) wW
  have h5 : ∑ i : Fin 5, wOf wtsQ (i.val + 2) = 21 := by decide
  rw [h5, tot_W] at h
  exact h

theorem tot_B : ∀ j, ∑ v : VB j, wB j v = NB j
  | 0 => by
    have h := sum_glueW (m := 5) (r := 3) (fun i : Fin 5 => wOf wtsB0 (i.val + 2)) wQ
    have h5 : ∑ i : Fin 5, wOf wtsB0 (i.val + 2) = 30 := by decide
    rw [h5, tot_Q] at h
    exact h
  | j + 1 => by
    have h := sum_glueW (m := 5) (r := 3) (C := VB j) (fun i : Fin 5 => wOf wtsBs (i.val + 2))
      (wB j)
    have h5 : ∑ i : Fin 5, wOf wtsBs (i.val + 2) = 18 := by decide
    rw [h5, tot_B j] at h
    show _ = 3 * NB j + 18
    rw [show 3 * NB j + 18 = 18 + 3 * NB j by ring]
    exact h

theorem card_VB_zero : Fintype.card (VB 0) = 116 := by
  have : Fintype.card (VB 0) = Fintype.card (GlueV 5 3 VQ) := Fintype.card_congr (Equiv.refl _)
  rw [this]; simp

theorem card_VB_succ (j : ℕ) : Fintype.card (VB (j + 1)) = 5 + 3 * Fintype.card (VB j) := by
  have : Fintype.card (VB (j + 1)) = Fintype.card (GlueV 5 3 (VB j)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [this]; simp [mul_comm]

/-- Number of vertices of `G_j` (terminals included): `118, 355, 1066, …`. -/
theorem card_gB_zero : Fintype.card (Bool ⊕ VB 0) = 118 := by
  rw [Fintype.card_sum, card_VB_zero]; rfl

theorem card_gB_one : Fintype.card (Bool ⊕ VB 1) = 355 := by
  rw [Fintype.card_sum, card_VB_succ, card_VB_zero]; rfl

theorem card_gB_two : Fintype.card (Bool ⊕ VB 2) = 1066 := by
  rw [Fintype.card_sum, card_VB_succ, card_VB_succ, card_VB_zero]; rfl

/-! ## The weight bound and the lower bound on `va_f` -/

/-- Weights on the whole graph (terminals `0`). -/
def wTot {C : Type} (w : C → ℕ) : Bool ⊕ C → ℕ := Sum.elim (fun _ => 0) w

theorem weight_of_prof {C : Type} [Fintype C] [DecidableEq C] {G : SimpleGraph (Bool ⊕ C)}
    {w : C → ℕ} {P : Bool → Bool → ℕ} (hP : ProfA G w P) (D : ℕ) (hD : ∀ b0 b1, P b0 b1 ≤ D)
    (S : Finset (Bool ⊕ C)) (hS : IsAcyclicSet G S) : ∑ v ∈ S, wTot w v ≤ D := by
  have e : ∑ v ∈ S, wTot w v = ∑ c, (if (.inr c : Bool ⊕ C) ∈ S then w c else 0) := by
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, Fintype.sum_sum_type]
    simp [wTot]
  rw [e]
  exact (hP S hS).trans (hD _ _)

/-- Weak duality for a weighted finite graph: `va_f ≥ N / M` in both forms. -/
theorem lower_bounds_gen {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → ℕ} {N M : ℕ} (hM : 0 < M) (hN : 0 < N) (htot : ∑ v, w v = N)
    (h : ∀ F, IsAcyclicSet G F → ∑ v ∈ F, w v ≤ M) :
    (N : ℝ) / M ≤ fracVertexArboricity G ∧ (N : ℝ) / M ≤ fracVertexArboricityBKKP G := by
  set y : V → ℝ := fun v => (w v : ℝ)
  have hy : ∀ v, 0 ≤ y v := fun v => by positivity
  have hM' : ∀ F : Finset V, IsAcyclicSet G F → ∑ v ∈ F, y v ≤ (M : ℝ) := by
    intro F hF; have := h F hF; simp only [y]; exact_mod_cast this
  have hsum : ∑ v, y v = (N : ℝ) := by
    simp only [y]; rw [← Nat.cast_sum, htot]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · refine le_fracVertexArboricity fun k x hx => ?_
    have := sum_le_of_fracArborization hy hMpos.le hM' hx
    rw [hsum] at this
    rw [div_le_iff₀ hMpos]; exact this
  · refine le_fracVertexArboricityBKKP fun k φ hφ => ?_
    have := sum_le_of_measureArborization hy hMpos.le hM' (by rw [hsum]; exact_mod_cast hN) hφ
    rw [hsum] at this
    rw [div_le_iff₀ hMpos]; exact this

theorem tabAt_le_three (b0 b1 : Bool) : tabAt [3, 1, 1, 0] (idx b0 b1) ≤ 3 := by
  cases b0 <;> cases b1 <;> decide

/-- **Every acyclic set of `G_j` has weight `≤ sB j + 3`.** -/
theorem weight_le (j : ℕ) (S : Finset (Bool ⊕ VB j)) (hS : IsAcyclicSet (gB j) S) :
    ∑ v ∈ S, wTot (wB j) v ≤ sB j + 3 :=
  weight_of_prof (profB j) _ (fun b0 b1 => by have := tabAt_le_three b0 b1; omega) S hS

theorem NB_pos (j : ℕ) : 0 < NB j := by
  cases j <;> simp [NB]

/-- **`va_f (G_j) ≥ NB j / (sB j + 3)`** (both forms). -/
theorem lower (j : ℕ) :
    (NB j : ℝ) / (sB j + 3 : ℕ) ≤ fracVertexArboricity (gB j) ∧
      (NB j : ℝ) / (sB j + 3 : ℕ) ≤ fracVertexArboricityBKKP (gB j) := by
  refine lower_bounds_gen (w := wTot (wB j)) (by omega) (NB_pos j) ?_ (weight_le j)
  rw [Fintype.sum_sum_type]
  simp [wTot, tot_B j]

/-- The identity `44 (sB j + 3) = 21 NB j + 79`, i.e. `NB j / (sB j + 3) = 44/21 - 79/(21 D)`. -/
theorem identity : ∀ j, 44 * (sB j + 3) = 21 * NB j + 79
  | 0 => by decide
  | j + 1 => by
    have := identity j
    simp only [sB, NB]
    omega

theorem sB_ge : ∀ j, j ≤ sB j
  | 0 => Nat.zero_le _
  | j + 1 => by have := sB_ge j; simp only [sB]; omega

/-! ## Planarity -/

noncomputable def phW : Fin (8 + 2) → ℝ × ℝ := fun h => rp K (getQ posW h.val)
noncomputable def phB : Fin (5 + 2) → ℝ × ℝ := fun h => rp K (getQ posB h.val)
noncomputable def LW : Fin 0 → Lens := fun e => lensOf K posW (([] : List LensD).getD e.val dfl)
noncomputable def LQ : Fin 4 → Lens := fun e => lensOf K posB (lensRim.getD e.val dfl)
noncomputable def LB : Fin 3 → Lens := fun e => lensOf K posB (lensSpk.getD e.val dfl)

theorem hostW : HostDraw HW heW phW LW :=
  hostDraw_of_cert edgesW K (by decide) posW [] [] heW rfl (fun e => e.elim0) (by decide +kernel)

theorem hostQ : HostDraw HB heQ phB LQ :=
  hostDraw_of_cert edgesB K (by decide) posB lensRim funRim heQ rfl (by decide +kernel)
    (by decide +kernel)

theorem hostB : HostDraw HB heB phB LB :=
  hostDraw_of_cert edgesB K (by decide) posB lensSpk funSpk heB rfl (by decide +kernel)
    (by decide +kernel)

noncomputable def pW : Bool ⊕ VW → ℝ × ℝ := gpos phW LW pT
noncomputable def pQ : Bool ⊕ VQ → ℝ × ℝ := gpos phB LQ pW

/-- The drawing of `G_j`. -/
noncomputable def pB : ∀ j, Bool ⊕ VB j → ℝ × ℝ
  | 0 => gpos phB LB pQ
  | j + 1 => gpos (C := VB j) phB LB (pB j)

theorem goodW : GoodD gW pW := glue_good hostW goodT
theorem goodQ : GoodD gQ pQ := glue_good hostQ goodW

theorem goodB : ∀ j, GoodD (gB j) (pB j)
  | 0 => glue_good hostB goodQ
  | j + 1 => glue_good (C := VB j) hostB (goodB j)

/-- **`G_j` is planar.** -/
theorem planar (j : ℕ) : IsPlanar (gB j) := ⟨pB j, (goodB j).plane⟩

end Bkkp.Pl.Fam

namespace Bkkp

open Pl Fam

/-- **Milestone 3.** For every `j`, `G_j` is planar with `va_f ≥ NB j / (sB j + 3)`, and
`44 (sB j + 3) = 21 NB j + 79`. -/
theorem planar_family (j : ℕ) :
    IsPlanar (gB j) ∧ (NB j : ℝ) / (sB j + 3 : ℕ) ≤ fracVertexArboricity (gB j) ∧
      (NB j : ℝ) / (sB j + 3 : ℕ) ≤ fracVertexArboricityBKKP (gB j) ∧
      44 * (sB j + 3) = 21 * NB j + 79 :=
  ⟨planar j, (lower j).1, (lower j).2, identity j⟩

theorem sub_lt_family (ε : ℝ) (hε : 0 < ε) (j : ℕ) (hj : 4 / ε < j) :
    44 / 21 - ε < (NB j : ℝ) / (sB j + 3 : ℕ) := by
  have hid : (44 : ℝ) * ((sB j + 3 : ℕ) : ℝ) = 21 * (NB j : ℝ) + 79 := by
    exact_mod_cast identity j
  have hD : (j : ℝ) ≤ ((sB j + 3 : ℕ) : ℝ) := by
    have := sB_ge j; exact_mod_cast (by omega : j ≤ sB j + 3)
  have hD0 : (0 : ℝ) < ((sB j + 3 : ℕ) : ℝ) := by positivity
  have h4 : 4 < ε * ((sB j + 3 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hε] at hj; nlinarith
  rw [lt_div_iff₀ hD0]
  nlinarith

/-- **`sup va_f ≥ 44/21` over finite planar graphs** (LP form). -/
theorem planarSupAtLeast_44_21 : PlanarSupAtLeast (44 / 21) := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (4 / ε)
  exact ⟨Bool ⊕ VB j, inferInstance, inferInstance, gB j, planar j,
    (sub_lt_family ε hε j hj).trans_le (lower j).1⟩

/-- **`sup va_f ≥ 44/21` over finite planar graphs** (BKKP's measure form). -/
theorem planarSupAtLeastBKKP_44_21 : PlanarSupAtLeastBKKP (44 / 21) := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (4 / ε)
  exact ⟨Bool ⊕ VB j, inferInstance, gB j, planar j,
    (sub_lt_family ε hε j hj).trans_le (lower j).2⟩

/-- `G_1` (355 vertices) already beats `52/25`: `va_f ≥ 585/281`. -/
theorem planar_family_one : IsPlanar (gB 1) ∧ Fintype.card (Bool ⊕ VB 1) = 355 ∧
    (585 / 281 : ℝ) ≤ fracVertexArboricity (gB 1) ∧
    (585 / 281 : ℝ) ≤ fracVertexArboricityBKKP (gB 1) ∧ (52 / 25 : ℝ) < 585 / 281 := by
  have h := lower 1
  have e : (NB 1 : ℝ) / (sB 1 + 3 : ℕ) = 585 / 281 := by norm_num [NB, sB]
  rw [e] at h
  exact ⟨planar 1, card_gB_one, h.1, h.2, by norm_num⟩

/-- `G_2` (1066 vertices): `va_f ≥ 1773/848 > 2.09`. -/
theorem planar_family_two : IsPlanar (gB 2) ∧ Fintype.card (Bool ⊕ VB 2) = 1066 ∧
    (1773 / 848 : ℝ) ≤ fracVertexArboricity (gB 2) ∧
    (1773 / 848 : ℝ) ≤ fracVertexArboricityBKKP (gB 2) ∧ (209 / 100 : ℝ) < 1773 / 848 := by
  have h := lower 2
  have e : (NB 2 : ℝ) / (sB 2 + 3 : ℕ) = 1773 / 848 := by norm_num [NB, sB]
  rw [e] at h
  exact ⟨planar 2, card_gB_two, h.1, h.2, by norm_num⟩

end Bkkp
