module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


-- Board
section
open Classical
noncomputable section
namespace Bishop
variable {X Y : Type} {R : X → X → Prop} {S : Y → Y → Prop}

def OK (R : X → X → Prop) (U : Set X) := ∀ x ∈ U, ∀ y ∈ U, R x y
def Good (R : X → X → Prop) (b : Bool) (U : Set X) :=
  OK R U ∧ (b = true → ∀ V, U ⊆ V → OK R V → V ⊆ U)
abbrev Pl (R : X → X → Prop) (b : Bool) := {U : Set X // Good R b U}
def count [Fintype X] (R : X → X → Prop) (b : Bool) := Fintype.card (Pl R b)

theorem extend [Fintype X] {U : Set X} (h : OK R U) :
    ∃ V, U ⊆ V ∧ Good R true V := by
  let F := Finset.univ.filter (fun V : Set X => U ⊆ V ∧ OK R V)
  have mem (V : Set X) : V ∈ F ↔ U ⊆ V ∧ OK R V := by simp [F]
  obtain ⟨V,hV,hmax⟩ := Finset.exists_max_image F (fun V => V.toFinset.card)
    ⟨U,(mem U).2 ⟨Set.Subset.rfl,h⟩⟩
  obtain ⟨hu,hv⟩ := (mem V).1 hV
  refine ⟨V,hu,hv,fun _ W hw ho => ?_⟩
  have he := Finset.eq_of_subset_of_card_le (show V.toFinset ⊆ W.toFinset by
    simpa using hw) (hmax W ((mem W).2 ⟨hu.trans hw,ho⟩))
  simpa using (show W.toFinset ⊆ V.toFinset from he.ge)

theorem mono [Fintype X] [Fintype Y] (b : Bool) (f : X → Y)
    (inj : Function.Injective f) (h : ∀ x y, S (f x) (f y) ↔ R x y) :
    count R b ≤ count S b := by
  have liftPl (u : Pl R b) : ∃ v : Pl S b, f ⁻¹' v.val = u.val := by
    have hi : OK S (f '' u.val) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (h x y).2 (u.property.1 x hx y hy)
    by_cases hb : b = true
    · obtain ⟨V,hs,hv⟩ := extend hi
      have sub : u.val ⊆ f ⁻¹' V := fun x hx => hs ⟨x,hx,rfl⟩
      refine ⟨⟨V,hb.symm ▸ hv⟩,Set.Subset.antisymm ?_ sub⟩
      exact u.property.2 hb _ sub (fun x hx y hy => (h x y).1 (hv.1 _ hx _ hy))
    · exact ⟨⟨_,hi,fun e => (hb e).elim⟩,Set.preimage_image_eq _ inj⟩
  choose g hg using liftPl
  exact Fintype.card_le_of_injective g (fun x y e => Subtype.ext
    ((hg x).symm.trans ((congrArg (fun v : Pl S b => f ⁻¹' v.val) e).trans (hg y))))

def two (R : X → X → Prop) (p q : Bool × X) := p.1 = q.1 → R p.2 q.2
def part (U : Set (Bool × X)) (b : Bool) : Set X := {x | (b,x) ∈ U}
theorem splitGood {U : Set (Bool × X)} {b : Bool} :
    Good (two R) b U ↔ ∀ c, Good R b (part U c) := by
  constructor
  · intro h c
    refine ⟨fun x hx y hy => h.1 (c,x) hx (c,y) hy rfl, ?_⟩
    intro hb V sub ok x hx
    let W : Set (Bool × X) := {p | if p.1 = c then p.2 ∈ V else p ∈ U}
    have s : U ⊆ W := by
      rintro ⟨d,z⟩ hz
      change if d = c then z ∈ V else (d,z) ∈ U
      split
      · subst d; exact sub hz
      · exact hz
    have w : OK (two R) W := by
      rintro ⟨d,z⟩ hz ⟨e,t⟩ ht (eq : d = e)
      subst e
      by_cases hd : d = c
      · exact ok z (by simpa [W,hd] using hz) t (by simpa [W,hd] using ht)
      · exact h.1 (d,z) (by simpa [W,hd] using hz) (d,t) (by simpa [W,hd] using ht) rfl
    exact h.2 hb W s w (show (c,x) ∈ W by simp [W,hx])
  · intro h
    constructor
    · rintro ⟨d,z⟩ hz ⟨e,t⟩ ht (eq : d = e)
      subst e; exact (h d).1 z hz t ht
    · rintro hb V sub ok ⟨c,x⟩ hx
      exact (h c).2 hb (part V c) (fun _ hy => sub hy)
        (fun y hy z hz => ok (c,y) hy (c,z) hz rfl) hx

theorem product [Fintype X] (b : Bool) : count (two R) b = count R b ^ 2 := by
  let e : Pl (two R) b ≃ Pl R b × Pl R b :=
    { toFun := fun u => (⟨_,splitGood.mp u.property false⟩,⟨_,splitGood.mp u.property true⟩)
      invFun := fun v => ⟨{p | p.2 ∈ (if p.1 then v.2 else v.1).val},
        splitGood.mpr (by intro c; cases c; exact v.1.property; exact v.2.property)⟩
      left_inv := by
        intro u; apply Subtype.ext; apply Set.ext; rintro ⟨c,x⟩; cases c <;> rfl
      right_inv := by intro v; rfl }
  unfold count
  rw [Fintype.card_congr e, Fintype.card_prod, pow_two]
end Bishop
end
end

-- Geometry
section
namespace Bishop
open Classical
noncomputable section
abbrev Sq (n : ℕ) := Fin n × Fin n
abbrev Tri (n : ℕ) := {p : Sq n // p.1.val + p.2.val + 1 < n}
variable {n : ℕ}
def d (p : Sq n) : ℤ := (p.1.val : ℤ) - p.2.val
def s (p : Sq n) : ℤ := (p.1.val : ℤ) + p.2.val + 1 - n
def safe (p q : Sq n) := p = q ∨ (d p ≠ d q ∧ s p ≠ s q)
def rook (p q : Tri n) := p = q ∨ (p.val.1 ≠ q.val.1 ∧ p.val.2 ≠ q.val.2)
def rankZ (x : ℤ) : ℕ := if x ≥ 0 then x.toNat else (-x-1).toNat

theorem unrank (r : ℕ) (c : ℤ) :
    ∃ z : ℤ, rankZ z = r ∧ z % 2 = c % 2 ∧ -(r:ℤ)-1 ≤ z ∧ z ≤ r := by
  by_cases h : (r:ℤ) % 2 = c % 2
  · exact ⟨r, by simp [rankZ],h,by omega,by omega⟩
  · refine ⟨-(r:ℤ)-1,?_,by omega,by omega,by omega⟩
    unfold rankZ; split <;> omega

theorem ranked {x y : ℤ} (h : x % 2 = y % 2) : rankZ x = rankZ y ↔ x = y := by
  unfold rankZ; split <;> split <;> omega

def col (p : Sq n) := decide (d p % 2 = 0)
theorem par (p q : Sq n) :
    (col p = col q ↔ d p % 2 = d q % 2) ∧
    (col p = col q ↔ s p % 2 = s q % 2) := by
  have parEq : col p = col q ↔ d p % 2 = d q % 2 := by
    by_cases a : d p % 2 = 0 <;> by_cases b : d q % 2 = 0 <;> simp [col,a,b] <;> omega
  rw [parEq]; unfold d s
  omega

theorem fits (p : Sq n) : rankZ (d p) + rankZ (s p) + 1 < n + 2 := by
  unfold rankZ d s; split <;> split <;> omega
def up (p : Sq n) : Bool × Tri (n+2) :=
  (col p, ⟨(⟨rankZ (d p),by have := fits p; omega⟩,
    ⟨rankZ (s p),by have := fits p; omega⟩),fits p⟩)

theorem up_inj : Function.Injective (@up n) := by
  intro p q h
  have c : col p = col q := congrArg Prod.fst h
  have h1 := (ranked ((par p q).1.mp c)).mp
    (show rankZ (d p) = rankZ (d q) from congrArg (fun t => t.2.val.1.val) h)
  have h2 := (ranked ((par p q).2.mp c)).mp
    (show rankZ (s p) = rankZ (s q) from congrArg (fun t => t.2.val.2.val) h)
  unfold d at h1; unfold s at h2
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem up_ok (p q : Sq n) : two rook (up p) (up q) ↔ safe p q := by
  by_cases c : col p = col q
  · have he : (up p).2 = (up q).2 ↔ p = q :=
      ⟨fun e => up_inj (Prod.ext c e),fun e => e ▸ rfl⟩
    unfold two rook safe
    rw [he]
    change (col p = col q → p = q ∨ _ ∧ _) ↔ _
    simp only [c, true_implies, ne_eq, Fin.ext_iff]
    change (p = q ∨ ¬rankZ (d p) = rankZ (d q) ∧ ¬rankZ (s p) = rankZ (s q)) ↔ _
    rw [ranked ((par p q).1.mp c),ranked ((par p q).2.mp c)]
  · exact ⟨fun _ => Or.inr ⟨fun e => c ((par p q).1.mpr (by rw [e])),
      fun e => c ((par p q).2.mpr (by rw [e]))⟩,fun _ e => (c e).elim⟩

theorem down_exists (t : Bool × Tri (n-2)) :
    ∃ p : Sq n, col p = t.1 ∧ rankZ (d p) = t.2.val.1.val ∧ rankZ (s p) = t.2.val.2.val := by
  let c : ℤ := if t.1 then 0 else 1
  obtain ⟨u,hu,pu,lu,uu⟩ := unrank t.2.val.1.val c
  obtain ⟨v,hv,pv,lv,uv⟩ := unrank t.2.val.2.val (c+1-n)
  have ht := t.2.property
  let x := (u+v+n-1)/2
  let y := (v-u+n-1)/2
  have ex : x - y = u := by unfold x y; omega
  have ey : x + y + 1 - n = v := by unfold x y; omega
  have xx : 0 ≤ x ∧ x < n := by omega
  have yy : 0 ≤ y ∧ y < n := by omega
  let p : Sq n := (⟨x.toNat,by omega⟩,⟨y.toNat,by omega⟩)
  have hd : d p = u := by simp [p,d,Int.toNat_of_nonneg xx.1,Int.toNat_of_nonneg yy.1,ex]
  have hs : s p = v := by simp [p,s,Int.toNat_of_nonneg xx.1,Int.toNat_of_nonneg yy.1,ey]
  refine ⟨p,?_,hd.symm ▸ hu,hs.symm ▸ hv⟩
  unfold col; rw [hd,pu]; cases e : t.1 <;> simp [c,e]

theorem sandwich (n : ℕ) (b : Bool) :
    count (@rook (n-2)) b ^ 2 ≤ count (@safe n) b ∧
    count (@safe n) b ≤ count (@rook (n+2)) b ^ 2 := by
  rw [← product, ← product]
  refine ⟨?_,mono b up up_inj up_ok⟩
  choose f hf using (@down_exists n)
  have inj : Function.Injective f := by
    intro a t e
    apply Prod.ext
    · rw [← (hf a).1, ← (hf t).1,e]
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · rw [← (hf a).2.1, ← (hf t).2.1,e]
      · rw [← (hf a).2.2, ← (hf t).2.2,e]
  apply mono b f inj
  intro a t
  rw [← up_ok]
  have c : (up (f a)).1 = (up (f t)).1 ↔ a.1 = t.1 := by
    change col (f a) = col (f t) ↔ _
    rw [(hf a).1,(hf t).1]
  have e1 : (up (f a)).2.val.1 = (up (f t)).2.val.1 ↔ a.2.val.1 = t.2.val.1 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    change rankZ (d (f a)) = rankZ (d (f t)) ↔ _
    rw [(hf a).2.1,(hf t).2.1]
  have e2 : (up (f a)).2.val.2 = (up (f t)).2.val.2 ↔ a.2.val.2 = t.2.val.2 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    change rankZ (s (f a)) = rankZ (s (f t)) ↔ _
    rw [(hf a).2.2,(hf t).2.2]
  simp only [two,rook,c,Subtype.ext_iff,Prod.ext_iff,e1,e2,ne_eq]

end
end Bishop
end

-- Cut
section
namespace Bishop
open Classical
noncomputable section
variable {n : ℕ}
def usedRow (U : Set (Tri n)) (i : Fin n) := ∃ p ∈ U, p.val.1 = i
def usedCol (U : Set (Tri n)) (j : Fin n) := ∃ p ∈ U, p.val.2 = j
def covered (U : Set (Tri n)) :=
  ∀ p : Tri n, usedRow U p.val.1 ∨ usedCol U p.val.2

theorem maximal_iff (U : Set (Tri n)) :
    Good rook true U ↔ OK rook U ∧ covered U := by
  constructor
  · intro h
    refine ⟨h.1, fun p => ?_⟩
    by_contra h0
    have avoid (q) (hq : q ∈ U) : q.val.1 ≠ p.val.1 ∧ q.val.2 ≠ p.val.2 :=
      ⟨fun e => h0 (.inl ⟨q,hq,e⟩),fun e => h0 (.inr ⟨q,hq,e⟩)⟩
    have ok : OK rook (insert p U) := by
      rintro x (rfl|hx) y (rfl|hy)
      · exact Or.inl rfl
      · obtain ⟨a,b⟩ := avoid y hy
        exact Or.inr ⟨Ne.symm a,Ne.symm b⟩
      · exact Or.inr (avoid x hx)
      · exact h.1 x hx y hy
    exact h0 (.inl ⟨p,h.2 rfl _ (Set.subset_insert _ _) ok (Set.mem_insert _ _),rfl⟩)
  · rintro ⟨h,c⟩
    refine ⟨h,fun _ V sub ok p hp => ?_⟩
    rcases c p with ⟨q,hq,e⟩|⟨q,hq,e⟩
    · rcases ok q (sub hq) p hp with rfl|h'
      · exact hq
      · exact (h'.1 e).elim
    · rcases ok q (sub hq) p hp with rfl|h'
      · exact hq
      · exact (h'.2 e).elim

-- Row i represents the tail i of an arc i → n-1-j. The column order is reversed.
def cutAt (U : Set (Tri n)) (r : Fin n) :=
    (∀ i : Fin n, i < r → usedRow U i) ∧
    (∀ j : Fin n, r.val + j.val + 1 < n → usedCol U j)

theorem cut_iff (hn : 0 < n) (U : Set (Tri n)) :
    Good rook true U ↔ OK rook U ∧ ∃ r, cutAt U r := by
  rw [maximal_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    let E := Finset.univ.filter (fun i : Fin n => ¬usedRow U i)
    have mem (i : Fin n) : i ∈ E ↔ ¬usedRow U i := by simp [E]
    have ne : E.Nonempty := by
      refine ⟨⟨n-1,by omega⟩,(mem _).2 ?_⟩
      rintro ⟨p,_,e⟩
      have t := p.property
      rw [e] at t
      simp only at t
      omega
    obtain ⟨r,hr,hm⟩ := Finset.exists_min_image E id ne
    refine ⟨r,fun i hi => ?_,fun j hj => ?_⟩
    · by_contra hn'
      exact (not_le_of_gt hi) (hm i ((mem i).2 hn'))
    · exact (h ⟨(r,j),hj⟩).resolve_left ((mem r).1 hr)
  · rintro ⟨r,hr,hc⟩ p
    by_cases t : p.val.1 < r
    · exact .inl (hr _ t)
    · have h := p.property
      exact .inr (hc _ (by omega))
end
end Bishop
end

-- Words
section
open Classical Function
noncomputable section
namespace Bishop
variable {n k : ℕ} {α β : Type}
def rev (i : Fin n) : Fin n := ⟨n-1-i.val,by omega⟩
@[simp] lemma rr (i : Fin n) : rev (rev i) = i := by
  apply Fin.ext; simp [rev]; omega
def src (p : Tri n) := p.val.1
def dst (p : Tri n) := rev p.val.2
lemma rising (p : Tri n) : src p < dst p := by
  have t := p.property
  change p.val.1.val < n-1-p.val.2.val; omega
lemma cell {i j : Fin n} (h : i < j) : ∃ p : Tri n, src p = i ∧ dst p = j :=
  ⟨⟨(i,rev j),by change i.val + (n-1-j.val)+1 < n; omega⟩,rfl,rr j⟩
def adj (w : Fin n → α) (i j : Fin n) :=
  i < j ∧ w i = w j ∧ ∀ z, i < z → z < j → w z ≠ w i
def board (w : Fin n → α) : Set (Tri n) := {p | adj w (src p) (dst p)}
lemma legal (w : Fin n → α) : OK rook (board w) := by
  intro p hp q hq
  change adj w (src p) (dst p) at hp
  change adj w (src q) (dst q) at hq
  have a : src p = src q ↔ dst p = dst q := by
    constructor
    · intro e
      rcases lt_trichotomy (dst p) (dst q) with u|u|u
      · exact (hq.2.2 _ (e ▸ hp.1) u (hp.2.1.symm.trans (congrArg w e))).elim
      · exact u
      · exact (hp.2.2 _ (e.symm ▸ hq.1) u (hq.2.1.symm.trans (congrArg w e.symm))).elim
    · intro e
      have eq := hp.2.1.trans ((congrArg w e).trans hq.2.1.symm)
      rcases lt_trichotomy (src p) (src q) with u|u|u
      · exact (hp.2.2 _ u (e.symm ▸ hq.1) eq.symm).elim
      · exact u
      · exact (hq.2.2 _ u (e ▸ hp.1) eq).elim
  by_cases s : src p = src q
  · have t := congrArg rev (a.mp s)
    simp only [dst,rr] at t
    exact Or.inl (Subtype.ext (Prod.ext s t))
  · exact Or.inr ⟨s,fun e => s (a.mpr (congrArg rev e))⟩

lemma next {w : Fin n → α} {i j : Fin n} (h : i < j) (e : w i = w j) :
    ∃ p ∈ board w, src p = i ∧ dst p ≤ j := by
  let D := Finset.univ.filter (fun z => i < z ∧ w i = w z)
  have mem (z) : z ∈ D ↔ i < z ∧ w i = w z := by simp [D]
  obtain ⟨z,hz,hm⟩ := Finset.exists_min_image D id ⟨j,(mem j).2 ⟨h,e⟩⟩
  obtain ⟨l,b⟩ := (mem z).1 hz
  obtain ⟨p,s,t⟩ := cell l
  refine ⟨p,?_,s,t ▸ ?_⟩
  · change adj w (src p) (dst p)
    rw [s,t]
    exact ⟨l,b,fun x a d c => (not_le_of_gt d) (hm x ((mem x).2 ⟨a,c.symm⟩))⟩
  · exact hm j ((mem j).2 ⟨h,e⟩)

lemma prev {w : Fin n → α} {i j : Fin n} (h : i < j) (e : w i = w j) :
    ∃ p ∈ board w, dst p = j ∧ i ≤ src p := by
  let D := Finset.univ.filter (fun z => z < j ∧ w z = w j)
  have mem (z) : z ∈ D ↔ z < j ∧ w z = w j := by simp [D]
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image D id ⟨i,(mem i).2 ⟨h,e⟩⟩
  obtain ⟨l,b⟩ := (mem z).1 hz
  obtain ⟨p,s,t⟩ := cell l
  refine ⟨p,?_,t,?_⟩
  · change adj w (src p) (dst p)
    rw [s,t]
    exact ⟨l,b,fun x a d c => (not_le_of_gt a) (hm x ((mem x).2 ⟨d,c.trans b⟩))⟩
  · rw [s]; exact hm i ((mem i).2 ⟨h,e⟩)

lemma same {w : Fin n → α} {v : Fin n → β} (e : board w = board v)
    {i j : Fin n} (h : w i = w j) : v i = v j := by
  suffices a : ∀ x y, x ≤ y → w x = w y → v x = v y by
    rcases le_total i j with t|t
    · exact a i j t h
    · exact (a j i t h.symm).symm
  intro x y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro l he
    rcases l.eq_or_lt with rfl|lt
    · rfl
    obtain ⟨p,hp,t,b⟩ := prev lt he
    have u : v (src p) = v (dst p) := (show p ∈ board v from e ▸ hp).2.1
    rw [← t] at he ⊢
    exact (ih _ (t ▸ rising p) b (he.trans hp.2.1.symm)).trans u

def parent (U : Set (Tri n)) (j : Fin n) := {p : Tri n // p ∈ U ∧ dst p = j}
def label (U : Set (Tri n)) (j : Fin n) : Fin n :=
  if h : ∃ p ∈ U, dst p = j then label U (src h.choose) else j
termination_by j.val
decreasing_by exact (show src h.choose < j from lt_of_lt_of_eq (rising h.choose) h.choose_spec.2)

lemma lab_le (U : Set (Tri n)) (j) : label U j ≤ j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [label]
    split
    · rename_i h
      have t : src h.choose < j := lt_of_lt_of_eq (rising h.choose) h.choose_spec.2
      exact (ih _ t).trans t.le
    · exact le_rfl

lemma represent (U : Set (Tri n)) (h : OK rook U) : board (label U) = U := by
  have step (i j : Fin n) (a : i < j) (e : label U i = label U j) :
      ∃ p ∈ U, dst p = j ∧ label U (src p) = label U i := by
    rw [label.eq_1 U j] at e
    split at e
    · rename_i t
      exact ⟨t.choose,t.choose_spec.1,t.choose_spec.2,e.symm⟩
    · exact ((not_le_of_gt a) (e ▸ lab_le U i)).elim
  have walk (i j : Fin n) (a : i < j) (e : label U i = label U j) :
      ∃ p ∈ U, dst p = j ∧ i ≤ src p ∧ label U (src p) = label U i := by
    induction j using WellFoundedLT.induction generalizing i with
    | ind j ih =>
      obtain ⟨p,hp,t,b⟩ := step i j a e
      rcases le_or_gt i (src p) with l|l
      · exact ⟨p,hp,t,l,b⟩
      obtain ⟨q,hq,tq,z,v⟩ := ih i a _ l b
      rcases h p hp q hq with rfl|hh
      · exact (a.ne (tq.symm.trans t)).elim
      rcases z.eq_or_lt with eq|lt
      · exact (hh.1 eq).elim
      -- An arc crossing i cannot have a second path from its tail to i.
      have aux : ∀ m : Fin n, m < j → src p < m → label U (src p) = label U m → False := by
        intro m
        induction m using WellFoundedLT.induction with
        | ind m im =>
          intro mj sm em
          obtain ⟨r,hr,tr,zr,vr⟩ := ih m mj _ sm em
          rcases h p hp r hr with rfl|hh'
          · exact (mj.ne (tr.symm.trans t)).elim
          exact im _ (tr ▸ rising r) (lt_trans (lt_of_lt_of_eq (rising r) tr) mj) (lt_of_le_of_ne zr hh'.1) vr.symm
      exact (aux i a l b).elim
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨p,hp,t,b,u⟩ := walk _ _ hq.1 hq.2.1
    have eq : src q = src p := b.eq_or_lt.resolve_right (fun lt =>
      hq.2.2 _ lt (t ▸ rising p) u)
    have eq2 := congrArg rev t
    simp only [dst,rr] at eq2
    exact (show q = p from Subtype.ext (Prod.ext eq eq2.symm)).symm ▸ hp
  · intro p hp
    have eq : label U (src p) = label U (dst p) := by
      rw [label.eq_1 U (dst p),dite_eq_left (show ∃ q ∈ U, dst q = dst p from ⟨p,hp,rfl⟩)]
      congr 2
      generalize_proofs t
      have ee := congrArg rev t.choose_spec.2
      simp only [dst,rr] at ee
      exact (h p hp _ t.choose_spec.1).resolve_right (fun a => a.2 ee.symm)
    refine ⟨rising p,eq,?_⟩
    intro z iz zj ez
    obtain ⟨q,hq,t,b,_⟩ := walk z _ zj (ez.trans eq)
    have ee := congrArg rev t
    simp only [dst,rr] at ee
    have qe := (h q hq p hp).resolve_right (fun a => a.2 ee)
    exact (not_le_of_gt iz) (qe ▸ b)
lemma relabel {w : Fin n → α} {f : α → β} (hf : Injective f) :
    board (f ∘ w) = board w := by
  ext p
  simp [board,adj,hf.eq_iff]

lemma compress {U : Set (Tri n)} (h : OK rook U) (hn : 0 < n) :
    ∃ j : Fin (n+1), 0 < j.val ∧ ∃ w : Fin n → Fin j.val, Surjective w ∧ board w = U := by
  let A := Set.range (label U)
  have a : Fintype.card A ≤ n := by simpa using Fintype.card_range_le (label U)
  let v : Fin n → A := fun i => ⟨label U i,i,rfl⟩
  let e := Fintype.equivFin A
  have sv : Surjective v := by rintro ⟨_,i,rfl⟩; exact ⟨i,rfl⟩
  have : Nonempty A := ⟨v ⟨0,hn⟩⟩
  refine ⟨⟨_,Nat.lt_succ_of_le a⟩,(show 0 < Fintype.card A from Fintype.card_pos),e ∘ v,e.surjective.comp sv,?_⟩
  rw [relabel e.injective,← relabel (show Injective (Subtype.val : A → Fin n) from Subtype.val_injective)]
  exact represent U h

-- A maximal word uses every label both before and after the cut, including its pivot.
lemma both {w : Fin n → α} (hs : Surjective w) {r : Fin n} (h : cutAt (board w) r) (x : α) :
    (∃ i, i ≤ r ∧ w i = x) ∧ (∃ i, r ≤ i ∧ w i = x) := by
  let D := Finset.univ.filter (fun i => w i = x)
  have mem (i) : i ∈ D ↔ w i = x := by simp [D]
  obtain ⟨y,hy⟩ := hs x
  have ne : D.Nonempty := ⟨y,(mem y).2 hy⟩
  obtain ⟨i,hi,mi⟩ := Finset.exists_min_image D id ne
  obtain ⟨j,hj,mj⟩ := Finset.exists_max_image D id ne
  refine ⟨⟨i,?_,(mem i).1 hi⟩,⟨j,?_,(mem j).1 hj⟩⟩
  · by_contra! a
    obtain ⟨p,hp,t⟩ := h.2 (rev i) (by change r.val + (n-1-i.val)+1 < n; omega)
    have e : dst p = i := (congrArg rev t).trans (rr i)
    have b : w (src p) = x := hp.2.1.trans ((congrArg w e).trans ((mem i).1 hi))
    exact (not_le_of_gt (lt_of_lt_of_eq (rising p) e)) (mi _ ((mem _).2 b))
  · by_contra! a
    obtain ⟨p,hp,t⟩ := h.1 j a
    have e : src p = j := t
    have b : w (dst p) = x := hp.2.1.symm.trans ((congrArg w e).trans ((mem j).1 hj))
    exact (not_le_of_gt (lt_of_eq_of_lt e.symm (rising p))) (mj _ ((mem _).2 b))

lemma join {m : ℕ} {v w : Fin m → α} (hv : Surjective v) (hw : Surjective w) :
    Good rook true (board (Fin.append v w)) := by
  apply (maximal_iff _).mpr
  refine ⟨legal _,fun p => ?_⟩
  let z := Fin.append v w
  by_cases a : (src p).val < m
  · obtain ⟨j,hj⟩ := hw (z (src p))
    have l : src p < Fin.natAdd m j := by change (src p).val < m+j.val; omega
    obtain ⟨q,hq,e,_⟩ := next l (show z (src p) = z _ from (Fin.append_right v w j).trans hj |>.symm)
    exact .inl ⟨q,hq,e⟩
  · obtain ⟨i,hi⟩ := hv (z (dst p))
    have l : Fin.castAdd m i < dst p := by
      have := rising p
      change i.val < (dst p).val; omega
    obtain ⟨q,hq,e,_⟩ := prev l (show z _ = z (dst p) from (Fin.append_left v w i).trans hi)
    have b := congrArg rev e
    simp only [dst,rr] at b
    exact .inr ⟨q,hq,b⟩

lemma permOf {w v : Fin n → Fin k} (hw : Surjective w) (hv : Surjective v)
    (e : board w = board v) : ∃ f : Equiv.Perm (Fin k), f ∘ w = v := by
  choose g hg using hw
  have a : (v ∘ g) ∘ w = v := funext fun i => same e (hg (w i))
  have b : Bijective (v ∘ g) := (Fintype.bijective_iff_surjective_and_card _).2
    ⟨Surjective.of_comp (g := w) (by rw [a]; exact hv),rfl⟩
  exact ⟨Equiv.ofBijective _ b,a⟩

abbrev Onto (m j : ℕ) := {w : Fin m → Fin j // Surjective w}
def O (m j : ℕ) := Fintype.card (Onto m j)

lemma paired (m j : ℕ) :
    O m j ^ 2 ≤ count (@rook (m+m)) true * j.factorial := by
  let b : Onto m j × Onto m j → Pl (@rook (m+m)) true :=
    fun t => ⟨_,join t.1.property t.2.property⟩
  let A := Set.range b
  have h (p : A) : ∃ t, b t = p.val := p.property
  choose g hg using h
  let word (t : Onto m j × Onto m j) := Fin.append t.1.val t.2.val
  have sur (t) : Surjective (word t) := by
    intro y
    obtain ⟨x,hx⟩ := t.1.property y
    exact ⟨Fin.castAdd m x,(Fin.append_left _ _ _).trans hx⟩
  let q (t) : A := ⟨b t,t,rfl⟩
  have ex (t) : ∃ f : Equiv.Perm (Fin j), f ∘ word (g (q t)) = word t :=
    permOf (sur _) (sur _) (congrArg Subtype.val (hg (q t)))
  choose f hf using ex
  have inj : Injective (fun t => (b t,f t)) := by
    intro t u e
    have eq : q t = q u := Subtype.ext (congrArg Prod.fst e)
    have fe : f t = f u := congrArg Prod.snd e
    have we : word t = word u := by rw [← hf t,eq,fe,hf]
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · simpa [word] using congrFun we (Fin.castAdd m i)
    · simpa only [word,Fin.append_right] using congrFun we (Fin.natAdd m i)
  simpa [Fintype.card_prod,Fintype.card_perm,O,pow_two,count] using
    Fintype.card_le_of_injective _ inj
end Bishop
end
end

-- Saddle
section
open Real
noncomputable section
namespace Bishop
def F (N x : ℝ) := N * log x - x * log x + x
def G (N x : ℝ) := 2*x*exp (-N/(2*x))

lemma tangent {K x : ℝ} (hk : 0 < K) (hx : 0 < x) :
    x * log K - x * log x ≤ K - x := by
  have h := log_le_sub_one_of_pos (div_pos hk hx)
  rw [log_div hk.ne' hx.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub,mul_sub, mul_div_cancel₀ _ hx.ne',mul_one] at t
  exact t

lemma maxF {K x : ℝ} (hk : 0 < K) (hx : 0 < x) (hl : 0 ≤ log K) :
    F (K*log K) x ≤ F (K*log K) K := by
  unfold F
  linarith [tangent hk hx,mul_le_mul_of_nonneg_left (tangent hx hk) hl]

lemma lowG {K x : ℝ} (hk : 0 < K) (hx : 0 < x) :
    2 * √K + ((2 + log K) / √K) * (x-K) ≤ G (K*log K) x := by
  have hr := sqrt_pos_of_pos hk
  have h := add_one_le_exp (-(K*log K)/(2*x) + log (√K))
  rw [exp_add, exp_log hr,log_sqrt hk.le] at h
  have t := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*x by positivity)
  apply le_of_mul_le_mul_right _ hr
  unfold G
  convert t using 1
  · field_simp
    nlinarith [sq_sqrt hk.le]
  · ring

lemma logPenalty {a : ℝ} (ha : 0 ≤ a) : a - log (1+a) ≤ a^2 := by
  have hp : 0 < 1+a := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have u : (1+a)⁻¹ ≤ 1-a+a^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [pow_nonneg ha 3]
  linarith

lemma tilt {K x a : ℝ} (hk : 0 < K) (hx : 0 < x) (hl : 0 ≤ log K) (ha : 0 ≤ a) :
    F (K*log K) x ≤ F (K*log K) K + log K*a*(x-K) + K*log K*a^2 := by
  have hp : 0 < 1+a := by linarith
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hx hp) hk)
  rw [log_div (mul_pos hx hp).ne' hk.ne',log_mul hx.ne' hp.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hk.le
  rw [mul_sub K (_ / K), mul_div_cancel₀ _ hk.ne'] at t
  unfold F
  linarith only [tangent hk hx,mul_le_mul_of_nonneg_left t hl,
    mul_le_mul_of_nonneg_left (logPenalty ha) (mul_nonneg hk.le hl)]

theorem saddle {N x K : ℝ} (hk : 0 < K) (hx : 0 < x) (hl : 1 ≤ log K)
    (hn : N = K*log K) :
    F N x - G N x ≤ F N K - 2 * √K + 9 * log K := by
  subst N
  have hp : 0 < log K := by linarith
  have hr := sqrt_pos_of_pos hk
  let a := (2+log K)/(√K*log K)
  have ha : 0 ≤ a := by unfold a; positivity
  have eq : log K*a = (2+log K)/√K := by unfold a; field_simp
  have cost : K*log K*a^2 ≤ 9*log K := by
    unfold a
    rw [div_pow,mul_pow,sq_sqrt hk.le]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hh : (2+log K)^2 ≤ 9*(log K)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hk.le hp.le)]
  have t := tilt hk hx hp.le ha
  rw [eq] at t
  linarith only [lowG hk hx,t,cost]
end Bishop
end
end

-- Transfer
section
open Real Classical
noncomputable section
namespace Bishop

theorem root {N : ℝ} (hn : exp 1 ≤ N) : ∃ x : ℝ, exp 1 ≤ x ∧ x ≤ N ∧ x*log x = N := by
  have h : ContinuousOn (fun x => x*log x) (Set.Icc (exp 1) N) :=
    continuousOn_id.mul (continuousOn_log.mono (by
      intro x hx; exact ne_of_gt ((exp_pos 1).trans_le hx.1)))
  have hn' : 0 < N := (exp_pos 1).trans_le hn
  have l := (le_log_iff_exp_le hn').mpr hn
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hn h
    (show N ∈ Set.Icc (exp 1*log (exp 1)) (N*log N) from
      ⟨by simpa using hn, by nlinarith⟩)
  exact ⟨x,hx.1,hx.2,he⟩

def K (N : ℝ) := if h : exp 1 ≤ N then (root h).choose else 1
def L (N : ℝ) := F N (K N)
lemma spec {N : ℝ} (hn : exp 1 ≤ N) :
    0 < K N ∧ 1 ≤ log (K N) ∧ K N ≤ N ∧ K N * log (K N) = N := by
  unfold K; rw [dite_eq_left hn]
  obtain ⟨a,b,c⟩ := (root hn).choose_spec
  have hp := (exp_pos 1).trans_le a
  exact ⟨hp,(le_log_iff_exp_le hp).mpr a,b,c⟩

lemma shift {N M : ℝ} (hn : exp 1 ≤ N) (h : N ≤ M) :
    L N ≤ L M ∧ L M ≤ L N + (M-N)*log M ∧
    √(K N) ≤ √(K M) ∧ √(K M) ≤ √(K N) + (M-N) := by
  obtain ⟨pn,ln,_,en⟩ := spec hn
  obtain ⟨pm,lm,bm,em⟩ := spec (hn.trans h)
  have ord : K N ≤ K M := by
    by_contra! hh
    have t := log_le_log pm hh.le
    nlinarith [mul_le_mul_of_nonneg_left t pm.le]
  have tmp := log_le_log pn ord
  have gap : K M - K N ≤ M - N := by
    nlinarith [mul_le_mul_of_nonneg_left tmp pm.le]
  have f1 := maxF pm pn (by linarith)
  have f2 := maxF pn pm (by linarith)
  rw [em] at f1
  rw [en] at f2
  refine ⟨?_,?_,sqrt_le_sqrt ord,?_⟩
  · unfold L; unfold F at *
    nlinarith
  · unfold L; unfold F at *
    linarith [mul_le_mul_of_nonneg_left (log_le_log pm bm) (sub_nonneg.mpr h)]
  · have r : 1 ≤ √(K N) := one_le_sqrt.mpr (by linarith [log_le_sub_one_of_pos pn])
    nlinarith [sq_sqrt pn.le,sq_sqrt pm.le,sqrt_le_sqrt ord]

lemma pos {X : Type} [Fintype X] (R : X → X → Prop) (b : Bool) :
    (0:ℝ) < count R b := by
  have emp : OK R ∅ := by intro x hx; cases hx
  obtain ⟨V,_,hv⟩ := extend emp
  have : 0 < count R b := Fintype.card_pos_iff.mpr
    ⟨⟨V,hv.1,fun _ => hv.2 rfl⟩⟩
  exact_mod_cast this

def T (n : ℕ) (b : Bool) : ℝ := log (count (@rook n) b)
def B (n : ℕ) (b : Bool) : ℝ := log (count (@safe n) b)
lemma logs (n : ℕ) (b : Bool) :
    2*T (n-2) b ≤ B n b ∧ B n b ≤ 2*T (n+2) b := by
  obtain ⟨h1,h2⟩ := sandwich n b
  have h3 := log_le_log (pow_pos (pos (@rook (n-2)) b) 2)
    (show ((count (@rook (n-2)) b : ℝ)^2) ≤ count (@safe n) b by exact_mod_cast h1)
  have h4 := log_le_log (pos (@safe n) b)
    (show (count (@safe n) b : ℝ) ≤ (count (@rook (n+2)) b : ℝ)^2 by exact_mod_cast h2)
  rw [log_pow] at h3 h4
  unfold T B; norm_num at h3 h4; exact ⟨h3,h4⟩

def rate (n : ℕ) : ℝ :=
  log ((count (@safe n) false : ℝ) / count (@safe n) true)

def Claim : Prop := ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  |rate n - 4*√(K n)| ≤ C * log n

def TriangleBounds (C : ℝ) (m : ℕ) : Prop :=
  |T m false - L m| ≤ C * log m ∧
  |T m true - (L m - 2 * √(K m))| ≤ C * log m

theorem transfer (C : ℝ) (hc : 0 ≤ C) (m₀ : ℕ)
    (proofOfTriangleBounds : ∀ m, m₀ ≤ m → TriangleBounds C m) : Claim := by
  obtain ⟨a,ha⟩ := exists_nat_gt (exp 1)
  refine ⟨8*C+32,by linarith,m₀+a+2,?_⟩
  intro n hn
  have nn : 2 ≤ n := by omega
  have el : exp 1 ≤ ↑(n-2 : ℕ) := ha.le.trans (Nat.cast_le.mpr (by omega))
  have ll : ((n-2 : ℕ):ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have uu : (n:ℝ) ≤ ↑(n+2 : ℕ) := Nat.cast_le.mpr (by omega)
  have pn := (exp_pos 1).trans_le (el.trans ll)
  have ln := (le_log_iff_exp_le pn).mpr (el.trans ll)
  have l1 := log_le_log ((exp_pos 1).trans_le el) ll
  have l2 : log ↑(n+2 : ℕ) ≤ 2*log n := by
    have q : (2:ℝ) ≤ n := by exact_mod_cast nn
    have t := log_le_log (pn.trans_le uu)
      (show ((n+2:ℕ):ℝ) ≤ (n:ℝ)^2 by push_cast; nlinarith)
    rw [log_pow] at t
    norm_num at t ⊢; exact t
  obtain ⟨_,sl,_,rl⟩ := shift el ll
  obtain ⟨_,su,_,ru⟩ := shift (el.trans ll) uu
  have dl : (n:ℝ) - ↑(n-2:ℕ) = 2 := by rw [Nat.cast_sub nn]; norm_num
  have du : (↑(n+2:ℕ):ℝ) - n = 2 := by push_cast; ring
  rw [dl] at sl rl
  rw [du] at su ru
  obtain ⟨al,ml⟩ := proofOfTriangleBounds (n-2) (by omega)
  obtain ⟨au,mu⟩ := proofOfTriangleBounds (n+2) (by omega)
  rw [abs_le] at al ml au mu
  obtain ⟨bl,bu⟩ := logs n false
  obtain ⟨cl,cu⟩ := logs n true
  have e : rate n = B n false - B n true := log_div (pos _ _).ne' (pos _ _).ne'
  rw [e,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left l1 hc,mul_le_mul_of_nonneg_left l2 hc]
end Bishop
end
end

-- Counts
section
open Classical Function
noncomputable section
namespace Bishop
variable {n k j m : ℕ}

lemma large {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty A] (f : A → B) :
    ∃ b, Nonempty {x // f x = b} ∧ Fintype.card A ≤ Fintype.card B * Fintype.card {x // f x = b} := by
  let D := Finset.univ.image f
  have ne : D.Nonempty := Finset.univ_nonempty.image f
  let g (b) := Fintype.card {x // f x = b}
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image D g ne
  obtain ⟨x,_,e⟩ := Finset.mem_image.mp hb
  refine ⟨b,⟨⟨x,e⟩⟩,?_⟩
  have t : ∑ i ∈ D, g i = Fintype.card A := by
    simp only [g,Fintype.card_subtype]
    convert Finset.sum_card_fiberwise_eq_card_filter Finset.univ D f using 1
    simp [D,Finset.filter_true_of_mem]
  rw [← t]
  exact (Finset.sum_le_card_nsmul D g _ hm).trans (by
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (Finset.card_le_univ D))

lemma wordLower (m k : ℕ) :
    ∃ j ≤ k, k^m ≤ (k+1) * (k.choose j * O m j) := by
  let R (w : Fin m → Fin k) := Finset.univ.image w
  let f (w : Fin m → Fin k) : Fin (k+1) := ⟨(R w).card,by
    have h := Finset.card_le_univ (R w); simp at h; omega⟩
  by_cases h : Nonempty (Fin m → Fin k)
  · obtain ⟨b,_,t⟩ := large f
    let A := {w // f w = b}
    let B := {s : Finset (Fin k) // s.card = b.val}
    let r (w : A) : B := ⟨R w.val,congrArg Fin.val w.property⟩
    let e (s : B) : (↥s.val) ≃ Fin b.val :=
      Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans s.property)
    let v (w : A) (i : Fin m) : ↥(r w).val := ⟨w.val i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have sv (w) : Surjective (v w) := by
      intro x
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show x.val ∈ R w.val from x.property)
      exact ⟨i,Subtype.ext hi⟩
    let pack (w : A) : Σ s : B, (Onto m b.val) :=
      ⟨r w,⟨e (r w) ∘ v w,(e _).surjective.comp (sv w)⟩⟩
    let read (u : Σ _s : B, Onto m b.val) (i : Fin m) := ((e u.1).symm (u.2.val i)).val
    have left (w : A) : read (pack w) = w.val := by funext i; simp [read,pack,v]
    have bound := Fintype.card_le_of_injective pack (fun x y hxy =>
      Subtype.ext ((left x).symm.trans ((congrArg read hxy).trans (left y))))
    refine ⟨b.val,by omega,?_⟩
    simp only [Fintype.card_fun,Fintype.card_fin] at t
    apply t.trans
    apply Nat.mul_le_mul_left
    simpa [Fintype.card_sigma,B,Fintype.card_finset_len,O] using bound
  · have z := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)
    simp only [Fintype.card_fun,Fintype.card_fin] at z
    exact ⟨0,by omega,by rw [z]; omega⟩

lemma lowerMax (m k : ℕ) :
    ∃ j ≤ k, (k^m)^2 ≤ (k+1)^2 * (k.choose j)^2 * (count (@rook (m+m)) true * j.factorial) := by
  obtain ⟨j,hj,t⟩ := wordLower m k
  refine ⟨j,hj,(Nat.pow_le_pow_left t 2).trans ?_⟩
  rw [mul_pow,mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_left _ (paired m j)

lemma ontoBound (n j : ℕ) : O n j ≤ count (@rook n) false * j.factorial := by
  by_cases h : Nonempty (Onto n j)
  · let b (w : Onto n j) : Pl (@rook n) false :=
      ⟨board w.val,legal _,by simp⟩
    obtain ⟨p,⟨u⟩,t⟩ := large b
    have ex (v : {x // b x = p}) : ∃ f : Equiv.Perm (Fin j), f ∘ u.val.val = v.val.val :=
      permOf u.val.property v.val.property (congrArg Subtype.val (u.property.trans v.property.symm))
    choose f hf using ex
    have inj : Injective f := by
      intro x y e
      apply Subtype.ext; apply Subtype.ext; rw [← hf x,e,hf]
    apply t.trans
    apply Nat.mul_le_mul_left
    simpa [Fintype.card_perm] using Fintype.card_le_of_injective f inj
  · unfold O; rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)]; omega

lemma lowerAll (n k : ℕ) :
    k^n ≤ (k+1) * (count (@rook n) false * k.factorial) := by
  obtain ⟨j,hj,t⟩ := wordLower n k
  apply t.trans; apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left _ (ontoBound n j)).trans ?_
  have e := Nat.choose_mul_factorial_mul_factorial hj
  have l : k.choose j * j.factorial ≤ k.factorial := by
    rw [← e]; exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  rw [mul_left_comm]; exact Nat.mul_le_mul_left _ l

lemma inflate (m j t : ℕ) :
    O m j * (j+t).factorial ≤ (j+t)^m * j.factorial * t.factorial := by
  let B := {s : Finset (Fin (j+t)) // s.card = j}
  let e (s : B) : (↥s.val) ≃ Fin j := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans s.property)
  let f (x : Onto m j × B) (i : Fin m) := ((e x.2).symm (x.1.val i)).val
  have ran (x) : Finset.univ.image (f x) = x.2.val := by
    ext i
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      exact ((e x.2).symm (x.1.val a)).property
    · intro h
      obtain ⟨a,ha⟩ := x.1.property (e x.2 ⟨i,h⟩)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by simp [f,ha]⟩
  have inj : Injective f := by
    rintro ⟨w,g⟩ ⟨v,h⟩ eq
    have a : g = h := Subtype.ext ((ran (w,g)).symm.trans (by rw [eq,ran]))
    subst h
    refine Prod.ext ?_ rfl; apply Subtype.ext; funext i
    exact (e g).symm.injective (Subtype.ext (congrFun eq i))
  have t1 := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,B,Fintype.card_finset_len,Fintype.card_fin,Fintype.card_fun] at t1
  have q := Nat.choose_mul_factorial_mul_factorial (show j ≤ j+t by omega)
  rw [Nat.add_sub_cancel_left] at q
  rw [← q,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t1)

lemma crowded (n : ℕ) (hn : 0 < n) (b : Bool) :
    ∃ (A : Type) (_ : Fintype A) (j : ℕ) (r : Fin n) (w : A → Fin n → Fin j),
    0 < j ∧ j ≤ n ∧ count (@rook n) b ≤ (n+1)*n*Fintype.card A ∧
    Injective (fun a => board (w a)) ∧ ∀ a, Surjective (w a) ∧ (b = true → cutAt (board (w a)) r) := by
  let X := Pl (@rook n) b
  have ex (x : X) : ∃ p : Fin (n+1) × Fin n, 0 < p.1.val ∧
      ∃ v : Fin n → Fin p.1.val, Surjective v ∧ board v = x.val ∧ (b = true → cutAt x.val p.2) := by
    obtain ⟨j,hj,v,hv,eq⟩ := compress x.property.1 hn
    by_cases h : b = true
    · obtain ⟨r,hr⟩ := ((cut_iff hn x.val).mp ⟨x.property.1,fun _ => x.property.2 h⟩).2
      exact ⟨(j,r),hj,v,hv,eq,fun _ => hr⟩
    · exact ⟨(j,⟨0,hn⟩),hj,v,hv,eq,fun t => (h t).elim⟩
  choose f hf using ex
  have : Nonempty X := Fintype.card_pos_iff.mp (by
    change 0 < count (@rook n) b; exact_mod_cast pos (@rook n) b)
  obtain ⟨p,ne,t⟩ := large f
  let A := {x // f x = p}
  have aux (x : A) : 0 < p.1.val ∧
      ∃ v : Fin n → Fin p.1.val, Surjective v ∧ board v = x.val.val ∧ (b = true → cutAt x.val.val p.2) :=
    by have tmp := hf x.val; rw [x.property] at tmp; exact tmp
  choose w hw using fun x => (aux x).2
  refine ⟨A,inferInstance,p.1.val,p.2,w,(aux (Classical.choice ne)).1,by omega,?_,?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin] at t; exact t
  · intro a c e
    exact Subtype.ext (Subtype.ext ((hw a).2.1.symm.trans (e.trans (hw c).2.1)))
  · intro a; exact ⟨(hw a).1,fun e => (hw a).2.1.symm ▸ (hw a).2.2 e⟩

lemma upper (n : ℕ) (hn : 0 < n) (b : Bool) :
    ∃ j : ℕ, 0 < j ∧ j ≤ n ∧
    (b = false → count (@rook n) b * j.factorial ≤ (n+1)*n*j^n) ∧
    (b = true → ∀ t, count (@rook n) b * j.factorial * ((j+t).factorial)^2 ≤
      (n+1)*n*(j+t)^(n+1)*(j.factorial*t.factorial)^2) := by
  obtain ⟨A,inst,j,r,w,hj,jn,ct,inj,h⟩ := crowded n hn b
  let f (x : A × Equiv.Perm (Fin j)) := x.2 ∘ w x.1
  have fi : Injective f := by
    rintro ⟨a,p⟩ ⟨c,q⟩ e
    have eq : board (p ∘ w a) = board (q ∘ w c) := congrArg board e
    rw [relabel p.injective,relabel q.injective] at eq
    obtain rfl := inj eq
    refine Prod.ext rfl ?_
    apply Equiv.ext
    intro i
    obtain ⟨u,rfl⟩ := (h a).1 i
    exact congrFun e u
  have aux : count (@rook n) b * j.factorial ≤ (n+1)*n*Fintype.card (A × Equiv.Perm (Fin j)) := by
    simpa [Fintype.card_prod,Fintype.card_perm,mul_assoc] using Nat.mul_le_mul_right j.factorial ct
  refine ⟨j,hj,jn,fun _ => aux.trans (Nat.mul_le_mul_left _ ?_),?_⟩
  · simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ fi
  intro hb t
  let l (i : Fin (r.val+1)) : Fin n := ⟨i.val,by omega⟩
  let u (i : Fin (n-r.val)) : Fin n := ⟨i.val+r.val,by omega⟩
  have hl (x) : Surjective (f x ∘ l) ∧ Surjective (f x ∘ u) := by
    have t1 (y) := both (x.2.surjective.comp (h x.1).1)
      (show cutAt (board (f x)) r by unfold f; rw [relabel x.2.injective]; exact (h _).2 hb) y
    constructor
    · intro y
      obtain ⟨i,hi,he⟩ := (t1 y).1
      exact ⟨⟨i.val,by omega⟩,he⟩
    · intro y
      obtain ⟨i,hi,he⟩ := (t1 y).2
      exact ⟨⟨i.val-r.val,by omega⟩,by change f x (u _) = y; rw [show u ⟨i.val-r.val,by omega⟩ = i by apply Fin.ext; simp [u]; omega]; exact he⟩
  let g (x) : Onto (r.val+1) j × Onto (n-r.val) j := (⟨_,(hl x).1⟩,⟨_,(hl x).2⟩)
  have gi : Injective g := by
    intro x y e; apply fi; funext i
    by_cases a : i ≤ r
    · exact congrFun (congrArg (fun z => z.1.val) e) ⟨i.val,by omega⟩
    · have et := congrFun (congrArg (fun z => z.2.val) e) ⟨i.val-r.val,by omega⟩
      change f x (u _) = f y (u _) at et
      rwa [show u ⟨i.val-r.val,by omega⟩ = i by apply Fin.ext; simp [u]; omega] at et
  have gd := Fintype.card_le_of_injective _ gi
  rw [Fintype.card_prod (Onto _ _) (Onto _ _)] at gd
  have zz := Nat.mul_le_mul (inflate (r.val+1) j t) (inflate (n-r.val) j t)
  have z : O (r.val+1) j * O (n-r.val) j * (j+t).factorial^2 ≤
      (j+t)^(n+1)*(j.factorial*t.factorial)^2 := by
    rw [show n+1 = (r.val+1)+(n-r.val) by omega,pow_add]
    convert zz using 1 <;> ring
  rw [mul_assoc ((n+1)*n)]
  exact (Nat.mul_le_mul_right _ (aux.trans (Nat.mul_le_mul_left _ gd))).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ z)
end Bishop
end
end

-- Factor
section
open Real
noncomputable section
namespace Bishop
def J (x : ℝ) := x*log x - x
def fac (n : ℕ) := log (n.factorial : ℝ)
lemma fp (n : ℕ) : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)

lemma Jdiff {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    (y-x)*log x ≤ J y - J x := by
  unfold J; linarith only [tangent a b]

lemma fact {n : ℕ} (p : 0 < n) :
    J n + 1 ≤ fac n ∧ fac n ≤ J n + 1 + log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n; norm_num [J,fac]
    have a : 0 < (n:ℝ) := by positivity
    have b : 0 < (n:ℝ)+1 := by positivity
    obtain ⟨l,r⟩ := ih (by omega)
    have e : fac (n+1) = log ((n:ℝ)+1) + fac n := by
      unfold fac
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,log_mul b.ne' (fp n).ne']
    rw [e,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [l,r,Jdiff a b,Jdiff b a]

lemma fac0 (n : ℕ) : J n ≤ fac n := by
  by_cases e : n = 0
  · subst n; simp [J,fac]
  · linarith [(fact (show 0 < n by omega)).1]

lemma facstep (n : ℕ) (t : ℕ) (h : 0 < n) :
    fac (n+t) ≥ fac n + (t:ℝ)*log n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have a : 0 < (n+t+1:ℕ) := by omega
    have b := log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr (show n ≤ n+t+1 by omega))
    have e : fac (n+(t+1)) = log (↑(n+t+1):ℝ) + fac (n+t) := by
      unfold fac; rw [← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul,
        log_mul (Nat.cast_pos.mpr a).ne' (fp _).ne']
    rw [e,Nat.cast_add t,Nat.cast_one]; linarith

lemma facDown (k j : ℕ) (hj : j ≤ k) :
    fac k - fac j ≤ (↑(k-j:ℕ):ℝ)*log k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst j; simp
  | succ k ih =>
    rcases hj.eq_or_lt with rfl|l
    · simp
    have q : 0 < (↑(k+1:ℕ):ℝ) := by positivity
    have e : fac (k+1) = log (↑(k+1:ℕ):ℝ) + fac k := by
      unfold fac; rw [Nat.factorial_succ,Nat.cast_mul,log_mul q.ne' (fp k).ne']
    have u : log k ≤ log ↑(k+1:ℕ) := by
      by_cases a : k = 0
      · subst k; simp
      · exact log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
    rw [e,show k+1-j = k-j+1 by omega,Nat.cast_add (k-j),Nat.cast_one]
    linarith only [ih (by omega),mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) (k-j))]

lemma costLower (k j : ℕ) (hk : 0 < k) (hj : j ≤ k) :
    2*log (k.choose j : ℝ) + fac j ≤ fac k + 2*√(k:ℝ) := by
  have a : 0 < (k:ℝ) := by positivity
  have b : 0 < (k.choose j:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have e : log (k.choose j : ℝ) + fac j + fac (k-j) = fac k := by
    unfold fac
    rw [← log_mul b.ne' (fp j).ne',← log_mul (mul_pos b (fp j)).ne' (fp _).ne',
      ← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hj]
  by_cases z : k-j = 0
  · have w := facDown k j hj; rw [z] at e w
    simp [fac] at e w ⊢
    linarith [sqrt_nonneg (k:ℝ)]
  have t := tangent (sqrt_pos_of_pos a) (show (0:ℝ) < ↑(k-j:ℕ) by positivity)
  rw [log_sqrt a.le] at t
  have v := fac0 (k-j)
  unfold J at v
  linarith only [facDown k j hj,e,t,v]

lemma shifted {N x : ℝ} (hn : exp 1 ≤ N) (hx : 0 < x) :
    F N x - 2*√x ≤ L N - 2*√(K N) + 4 := by
  obtain ⟨p,l,_,e⟩ := spec hn
  have r := sqrt_pos_of_pos p
  have h : 0 < log (K N) := by linarith
  unfold L
  by_cases a : K N ≤ x
  · have t := maxF p hx h.le
    rw [e] at t
    linarith [sqrt_le_sqrt a]
  have le := le_of_not_ge a
  let z := 2/(√(K N)*log (K N))
  have t := tilt p hx h.le (show 0 ≤ z by unfold z; positivity)
  rw [e] at t
  have eq : log (K N)*z = 2/√(K N) := by unfold z; field_simp
  have c : N*z^2 ≤ 4 := by
    unfold z; rw [div_pow,mul_pow,sq_sqrt p.le,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show log (K N) ≤ log (K N)^2 by nlinarith) p.le]
  rw [eq] at t
  have w : 2/√(K N)*(x-K N) ≤ 2*√x - 2*√(K N) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ r]
    nlinarith [sq_sqrt p.le,sq_sqrt hx.le,mul_le_mul_of_nonneg_left (sqrt_le_sqrt le) (sqrt_nonneg x)]
  linarith only [t,c,w]
end Bishop
namespace Bishop
lemma rounded {N : ℝ} (hn : exp 1 ≤ N) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ K N ∧ L N - 2 * log N ≤ F N k := by
  obtain ⟨p,l,b,e⟩ := spec hn
  let k := ⌊K N⌋₊
  have h : 1 ≤ k := (Nat.one_le_floor_iff _).2 (by linarith [log_le_sub_one_of_pos p])
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h
  have pk : 0 < (k:ℝ) := by linarith
  have a : (k:ℝ) ≤ K N := Nat.floor_le p.le
  have d : K N < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,h,a,?_⟩
  have u : N ≤ 2*k*log N := by
    nlinarith [log_le_log p b,mul_le_mul_of_nonneg_left (log_le_log p b) p.le]
  have z : N*(log (K N) - log k) ≤ 2*log N := by
    have x : (k:ℝ)*(log (K N) - log k) ≤ 1 := by linarith [tangent p pk]
    apply le_of_mul_le_mul_left _ pk
    linarith only [u,mul_le_mul_of_nonneg_left x (p.le.trans b)]
  have v := Jdiff pk p
  unfold J at v
  unfold L F
  linarith only [z,v,mul_nonneg (sub_nonneg.mpr a) (log_nonneg hk)]

lemma offset {j : ℕ} (h : 0 < j) :
    ∃ t : ℕ, 0 < t ∧ t ≤ j ∧
      fac j + 2*fac t - fac (j+t) ≤ -2*√(↑(j+t:ℕ):ℝ) + 6 + 2*log j := by
  have a : (1:ℝ) ≤ j := by exact_mod_cast h
  have b := one_le_sqrt.mpr a
  let t := ⌊√(j:ℝ)⌋₊
  have c : 1 ≤ t := (Nat.one_le_floor_iff _).2 b
  have q : 0 < (t:ℝ) := Nat.cast_pos.mpr c
  have d : (t:ℝ) ≤ √(j:ℝ) := Nat.floor_le (sqrt_nonneg _)
  have f : √(j:ℝ) < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have e := sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
  have w : (t:ℝ) ≤ j := by nlinarith
  refine ⟨t,c,by exact_mod_cast w,?_⟩
  have s : √(↑(j+t:ℕ):ℝ) ≤ (t:ℝ)+2 := by
    rw [Nat.cast_add]
    nlinarith [sq_sqrt (show 0 ≤ (j:ℝ)+t by positivity),sqrt_nonneg ((j:ℝ)+t)]
  have l := log_le_log q d
  rw [log_sqrt (by positivity)] at l
  have r := (fact c).2
  unfold J at r
  linarith only [s,facstep j t h,r,log_le_log q w,mul_le_mul_of_nonneg_left l q.le]
end Bishop
end
end

-- Bounds
section
open Real Classical
noncomputable section
namespace Bishop

lemma triMono {m n : ℕ} (h : m ≤ n) (b : Bool) : count (@rook m) b ≤ count (@rook n) b := by
  let f (p : Tri m) : Tri n :=
    ⟨(Fin.castLE h p.val.1, Fin.castLE h p.val.2),lt_of_lt_of_le p.property h⟩
  have inj : Function.Injective f := by
    intro p q e
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg (fun t => t.val.1.val) e))
      (Fin.ext (congrArg (fun t => t.val.2.val) e)))
  apply mono b f inj
  intro p q
  unfold rook
  rw [inj.eq_iff]
  simp only [f,ne_eq,Fin.ext_iff,Fin.val_castLE]

lemma lg {a b : ℕ} (h : a ≤ b) (p : 0 < a) : log (a:ℝ) ≤ log (b:ℝ) :=
  log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr h)
lemma cp (n : ℕ) (b : Bool) : 0 < count (@rook n) b := by exact_mod_cast pos (@rook n) b

lemma rawUpperAll {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, 0 < j ∧ j ≤ n ∧
    T n false + fac j ≤ log ((n:ℝ)+1) + log n + (n:ℝ)*log j := by
  obtain ⟨j,hj,jn,u,_⟩ := upper n hn false
  have pc := cp n false
  have fj := Nat.factorial_pos j
  have v := lg (u rfl) (by positivity)
  simp (disch := positivity) only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    log_mul,log_pow] at v
  exact ⟨j,hj,jn,v⟩

lemma rawUpperMax {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, 0 < j ∧ j ≤ n ∧ ∀ t : ℕ,
    T n true + fac j + 2*fac (j+t) ≤
    log ((n:ℝ)+1) + log n + ((n:ℝ)+1)*log ↑(j+t:ℕ) + 2*(fac j + fac t) := by
  obtain ⟨j,hj,jn,_,u⟩ := upper n hn true
  refine ⟨j,hj,jn,fun t => ?_⟩
  have pc := cp n true
  have fj := Nat.factorial_pos j
  have ft := Nat.factorial_pos t
  have fx := Nat.factorial_pos (j+t)
  have v := lg (u rfl t) (by positivity)
  simp (disch := positivity) only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    log_mul,log_pow,Nat.cast_ofNat] at v
  rw [Nat.cast_add j t]
  exact v

lemma rawLowerAll (n k : ℕ) (hk : 0 < k) :
    (n:ℝ)*log k ≤ log ((k:ℝ)+1) + (T n false + fac k) := by
  have pc := cp n false
  have fk := Nat.factorial_pos k
  have v := lg (lowerAll n k) (by positivity)
  simp (disch := positivity) only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    log_mul,log_pow] at v
  exact v

lemma rawLowerMax (m k : ℕ) (hk : 0 < k) :
    2*((m:ℝ)*log k) ≤ 2*log ((k:ℝ)+1) + T (m+m) true + fac k + 2*√(k:ℝ) := by
  obtain ⟨j,hj,u⟩ := lowerMax m k
  have pc := cp (m+m) true
  have fj := Nat.factorial_pos j
  have ch := Nat.choose_pos hj
  have v := lg u (by positivity)
  simp (disch := positivity) only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    log_mul,log_pow,Nat.cast_ofNat] at v
  unfold T
  have a := costLower k j hk hj
  unfold fac at *
  linarith only [a,v]
end Bishop
end
end

-- Result
section
open Real
namespace Bishop

lemma upperBounds {n : ℕ} (hn : exp 1 ≤ (n:ℝ)) :
    T n false ≤ L n + 20*log n ∧
    T n true ≤ L n - 2*√(K n) + 20*log n := by
  have pn := (exp_pos 1).trans_le hn
  have ln := (le_log_iff_exp_le pn).mpr hn
  have nn := Nat.cast_pos.mp pn
  have sz : 2 ≤ (n:ℝ) := by linarith [log_le_sub_one_of_pos pn]
  have sml {x : ℝ} (p : 0 < x) (e : x ≤ 2*n) : log x ≤ 2*log n := by
    have q := log_le_log p (show x ≤ (n:ℝ)^2 by nlinarith)
    rw [log_pow] at q; norm_num at q; exact q
  have l1 := sml (show 0 < (n:ℝ)+1 by positivity) (by linarith)
  constructor
  · obtain ⟨j,hj,_,v⟩ := rawUpperAll nn
    obtain ⟨p,l,_,e⟩ := spec hn
    have u := maxF p (Nat.cast_pos.mpr hj) (by linarith)
    rw [e] at u
    have f := fac0 j
    unfold J at f
    unfold L
    unfold F at *
    linarith only [f,u,v,ln,l1]
  · obtain ⟨j,hj,jn,v⟩ := rawUpperMax nn
    obtain ⟨t,_,tj,d⟩ := offset hj
    have q : (0:ℝ) < ↑(j+t:ℕ) := Nat.cast_pos.mpr (show 0 < j+t by omega)
    have a := shifted hn q
    have lj := lg jn hj
    have lx := sml q (by exact_mod_cast (show j+t ≤ 2*n by omega))
    have r := fac0 (j+t)
    unfold J at r
    unfold F at a
    linarith only [d,r,v t,a,ln,l1,lx,lj]

lemma lowerBounds {n : ℕ} (hn : exp 1 ≤ (n:ℝ)) :
    L n - 20*log n ≤ T n false ∧
    L n - 2*√(K n) - 20*log n ≤ T n true := by
  have pn := (exp_pos 1).trans_le hn
  have ln := (le_log_iff_exp_le pn).mpr hn
  obtain ⟨k,hk,kn,u⟩ := rounded hn
  have b := kn.trans (spec hn).2.2.1
  have lk := log_le_log (Nat.cast_pos.mpr hk) b
  have l1 : log ((k:ℝ)+1) ≤ 2*log n := by
    have q := log_le_log (show 0 < (k:ℝ)+1 by positivity)
      (show (k:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith [log_le_sub_one_of_pos pn])
    rw [log_pow] at q; norm_num at q; exact q
  have f := (fact hk).2
  unfold J at f
  unfold F at u
  constructor
  · linarith only [rawLowerAll n k hk,f,u,ln,l1,lk]
  · let m := n/2
    have le : m+m ≤ n := by unfold m; omega
    have lo : n ≤ m+m+1 := by unfold m; omega
    have a : (n:ℝ) ≤ ↑m+↑m+1 := by exact_mod_cast lo
    have q : T (m+m) true ≤ T n true := lg (triMono le true) (cp _ true)
    linarith only [q,rawLowerMax m k hk,f,u,ln,l1,lk,sqrt_le_sqrt kn,
      mul_le_mul_of_nonneg_right a (log_natCast_nonneg k)]

theorem triangles (n : ℕ) (hn : exp 1 ≤ (n:ℝ)) : TriangleBounds 20 n := by
  obtain ⟨a,b⟩ := lowerBounds hn
  obtain ⟨c,d⟩ := upperBounds hn
  unfold TriangleBounds
  rw [abs_le,abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem fullResult : Claim := by
  obtain ⟨a,ha⟩ := exists_nat_gt (exp 1)
  exact transfer 20 (by norm_num) a (fun n h => triangles n (ha.le.trans (Nat.cast_le.mpr h)))
end Bishop
end

-- Limit
section
open Real Filter Topology
namespace Bishop

theorem squareBound (n : ℕ) (hn : 5 ≤ n) :
    |rate n - 4*√(K n)| ≤ 192 * log n := by
  have ha : exp 1 < (3:ℕ) := by norm_num; linarith [exp_one_lt_d9]
  have proofOfTriangleBounds (m : ℕ) (hm : 3 ≤ m) := triangles m (ha.le.trans (Nat.cast_le.mpr hm))
  have nn : 2 ≤ n := by omega
  have el : exp 1 ≤ ↑(n-2 : ℕ) := ha.le.trans (Nat.cast_le.mpr (by omega))
  have ll : ((n-2 : ℕ):ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have uu : (n:ℝ) ≤ ↑(n+2 : ℕ) := Nat.cast_le.mpr (by omega)
  have pn := (exp_pos 1).trans_le (el.trans ll)
  have ln := (le_log_iff_exp_le pn).mpr (el.trans ll)
  have l1 := log_le_log ((exp_pos 1).trans_le el) ll
  have l2 : log ↑(n+2 : ℕ) ≤ 2*log n := by
    have q : (2:ℝ) ≤ n := by exact_mod_cast nn
    have t := log_le_log (pn.trans_le uu)
      (show ((n+2:ℕ):ℝ) ≤ (n:ℝ)^2 by push_cast; nlinarith)
    rw [log_pow] at t
    norm_num at t ⊢; exact t
  obtain ⟨_,sl,_,rl⟩ := shift el ll
  obtain ⟨_,su,_,ru⟩ := shift (el.trans ll) uu
  have dl : (n:ℝ) - ↑(n-2:ℕ) = 2 := by rw [Nat.cast_sub nn]; norm_num
  have du : (↑(n+2:ℕ):ℝ) - n = 2 := by push_cast; ring
  rw [dl] at sl rl
  rw [du] at su ru
  obtain ⟨al,ml⟩ := proofOfTriangleBounds (n-2) (by omega)
  obtain ⟨au,mu⟩ := proofOfTriangleBounds (n+2) (by omega)
  rw [abs_le] at al ml au mu
  obtain ⟨bl,bu⟩ := logs n false
  obtain ⟨cl,cu⟩ := logs n true
  have e : rate n = B n false - B n true := log_div (pos _ _).ne' (pos _ _).ne'
  rw [e,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left l1 (show (0:ℝ) ≤ 20 by norm_num),mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ 20 by norm_num)]

theorem limitFour :
    Tendsto (fun n : ℕ => rate n / √(K n)) atTop (𝓝 4) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  let D := 1536/ε
  have pd : 0 < D := by unfold D; positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (((D^2)^2)^2)
  refine ⟨a+5,fun n hn => ?_⟩
  have h5 : 5 ≤ n := by omega
  have en : exp 1 ≤ (n:ℝ) := by
    have q : (5:ℝ) ≤ n := by exact_mod_cast h5
    linarith [exp_one_lt_d9]
  obtain ⟨p,l,_,e⟩ := spec en
  have pn := (exp_pos 1).trans_le en
  have nk : (n:ℝ) ≤ (K n)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) p.le]
  have big : ((D^2)^2)^2 < (K n)^2 :=
    lt_of_lt_of_le ha ((Nat.cast_le.mpr (show a ≤ n by omega)).trans nk)
  have r := sqrt_pos_of_pos p
  have u := sqrt_pos_of_pos r
  have b : (D^2)^2 < K n := by nlinarith [sq_nonneg (D^2)]
  have c : D^2 < √(K n) := by nlinarith [sq_sqrt p.le,sq_nonneg D]
  have d : D < √(√(K n)) := by nlinarith [sq_sqrt r.le]
  have m := (div_lt_iff₀ he).mp d
  have logBound : log n ≤ 8 * √(√(K n)) := by
    have h := log_le_log pn nk
    rw [log_pow] at h
    norm_num at h
    have t := log_le_sub_one_of_pos u
    rw [log_sqrt r.le,log_sqrt p.le] at t
    linarith
  have fin : 192 * log n < ε * √(K n) := by
    have v := mul_lt_mul_of_pos_right m u
    rw [mul_right_comm,← pow_two,sq_sqrt r.le] at v
    linarith
  rw [Real.dist_eq,div_sub' r.ne',mul_comm _ (4:ℝ),abs_div,abs_of_pos r,div_lt_iff₀ r]
  exact lt_of_le_of_lt (squareBound n h5) fin
end Bishop
end

open Classical Real Filter Topology
noncomputable section
namespace BishopRate

/-- A fixed square with zero-based coordinates. -/
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- No two distinct bishops lie on a common difference or sum diagonal.
The constant shift in the sum coordinate centers it at the middle diagonal. -/
def legal {n : ℕ} (U : Set (Cell n)) :=
  ∀ p ∈ U, ∀ q ∈ U, p = q ∨
    ((p.1.val : ℤ) - p.2.val ≠ (q.1.val : ℤ) - q.2.val ∧
     (p.1.val : ℤ) + p.2.val + 1 - n ≠ (q.1.val : ℤ) + q.2.val + 1 - n)

/-- Count all legal subsets or only those maximal under inclusion.
The empty placement is legal. Symmetries are not factored out. -/
def placements (n : ℕ) (maximal : Bool) :=
  Fintype.card {U : Set (Cell n) // legal U ∧
    (maximal = true → ∀ V, U ⊆ V → legal V → V ⊆ U)}

/-- Negative natural logarithm of the maximal fraction. -/
def gap (n : ℕ) := log ((placements n false : ℝ) / placements n true)

/-- The scale K satisfies K log K = n, K > 1 for every n at least 3.
The error is bounded by 192 log n from n = 5. The normalized gap tends to four. -/
theorem maximalBishops :
    ∃ K : ℕ → ℝ, (∀ n : ℕ, 3 ≤ n → 1 < K n ∧ K n * log (K n) = n) ∧
      (∀ n : ℕ, 5 ≤ n → |gap n - 4 * √(K n)| ≤ 192 * log n) ∧
      Tendsto (fun n => gap n / √(K n)) atTop (𝓝 4) := by

  have eq (n : ℕ) : gap n = Bishop.rate n := by
    have same (b : Bool) : placements n b = Bishop.count (@Bishop.safe n) b := by
      apply Fintype.card_congr
      exact ⟨fun u => ⟨u.val,u.property⟩,fun u => ⟨u.val,u.property⟩,fun _ => rfl,fun _ => rfl⟩
    unfold gap Bishop.rate; rw [same,same]
  rw [funext eq]
  refine ⟨fun n => Bishop.K n, ?_, Bishop.squareBound, Bishop.limitFour⟩
  intro n hn
  have e : exp 1 ≤ (n : ℝ) := by
    have q : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith [exp_one_lt_d9]
  obtain ⟨p,l,_,a⟩ := Bishop.spec e
  exact ⟨by linarith [log_le_sub_one_of_pos p],a⟩
end BishopRate
end
