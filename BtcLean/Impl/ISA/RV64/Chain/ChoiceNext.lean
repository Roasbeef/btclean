import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyPlus
import BtcLean.Impl.ISA.RV64.Chain.ChoicePlan

/-!
  # The choice of the best chain behind btcd's connectBestChain

  Each result of connectBestChain keeps what btcd knows about the chains in its block index.
  The chain of the new block is not an exception any more.

  Checked claims:
  * `ChainChoice.next`: the best chain and the status of the nodes may change like this.
  * `ChainChoice.stay`: the chain of the new block does not have more work.
  * `ChainChoice.invalid`: a node below the new block has a failed check.
  * `ChainChoice.refuse`: the function checkConnectBlock refuses a block of the branch.
  * `ChainChoice.switch`: it accepts all of them.
  * `ChainChoice.refuse_top`, `ChainChoice.extend`: the same for a block on top of the best chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus.Pow
open Go

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {g y t t' x v : Word} {W W' : Word → Word}
  {bs cs cs' F : List BtcLean.Block} {B : BtcLean.Block} {k j n : Nat}

/-- The bit for valid blocks does not change the bits for failed checks. -/
theorem bits_valid (w : Word) : (w ||| 2#64) &&& 255#64 &&& 12#64 = w &&& 12#64 := by bv_decide

/-- The bits for failed checks do not change the bit for valid blocks. -/
theorem bits_failed {b : Word} (w : Word) (one : b = 4#64 ∨ b = 8#64) :
    (w ||| b) &&& 255#64 &&& 2#64 = w &&& 2#64 := by
  rcases one with rfl | rfl <;> bv_decide

/-- One of the bits for failed checks is set. -/
theorem bits_set {b : Word} (w : Word) (one : b = 4#64 ∨ b = 8#64) :
    (w ||| b) &&& 255#64 &&& 12#64 ≠ 0#64 := by
  rcases one with rfl | rfl <;> bv_decide

/-- The best chain and the status of the nodes may change like this. -/
theorem ChainChoice.next (h : ChainChoice G C S ks stored g W y t cs)
    (tip : KnownAt G C S ks stored g t' cs') (valid : Accepted C cs')
    (work : chainWork (C.after cs).headers ≤ chainWork (C.after cs').headers)
    (keep : ∀ x, W x &&& 12#64 ≠ 0#64 → W' x &&& 12#64 ≠ 0#64)
    (good : ∀ x, W' x &&& 2#64 ≠ 0#64 → W x &&& 2#64 ≠ 0#64 ∨
      ∀ B bs, KnownAt G C S ks stored g x (B :: bs) → C.accepts (C.after bs) B)
    (bad : ∀ x, W' x &&& 12#64 ≠ 0#64 → W x &&& 12#64 ≠ 0#64 ∨
      ∀ bs, KnownAt G C S ks stored g x bs → Refuted C bs)
    (last : ∀ bs, KnownAt G C S ks stored g y bs →
      chainWork (C.after cs').headers < chainWork (C.after bs).headers →
        ∃ j ≤ bs.length, W' (back S y j) &&& 12#64 ≠ 0#64) :
    ChainChoice G C S ks stored g W' 0#64 t' cs' where
  tip := tip
  root := h.root
  valid := valid
  checked x B bs known bit := (good x bit).elim (h.checked x B bs known) fun all => all B bs known
  failed x bs known bit := (bad x bit).elim (h.failed x bs known) fun all => all bs known
  most x bs known _ more := by
    by_cases eq : x = y
    · subst eq
      exact last bs known more
    · obtain ⟨j, le, bit⟩ := h.most x bs known eq (work.trans_lt more)
      exact ⟨j, le, keep _ bit⟩

/-- The chain of the new block does not have more work. -/
theorem ChainChoice.stay (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y bs)
    (less : chainWork (C.after bs).headers ≤ chainWork (C.after cs).headers) :
    ChainChoice G C S ks stored g W 0#64 t cs := by
  refine h.next h.tip h.valid le_rfl (fun _ => id) (fun _ => .inl) (fun _ => .inl)
    fun bs' one more => ?_
  rw [one.unique known] at more
  exact absurd less more.not_ge

/-- Nodes above a refused block belong to refused chains. -/
theorem KnownAt.refuted (known : KnownAt G C S ks stored g y bs) (bad : Refuted C (bs.drop j))
    (le : k ≤ j) (low : j ≤ bs.length) (one : KnownAt G C S ks stored g (back S y k) cs) :
    Refuted C cs := by
  rw [one.unique (known.drop (le.trans low))]
  refine Refuted.lower (k := j - k) ?_
  rwa [List.drop_drop, Nat.add_sub_cancel' le]

/-- The last block of the chain of a node below. -/
theorem KnownAt.entry (known : KnownAt G C S ks stored g y bs) (le : k ≤ bs.length)
    (one : KnownAt G C S ks stored g (back S y k) (B :: F)) :
    bs[k]? = some B ∧ bs.drop (k + 1) = F := by
  have same := one.unique (known.drop le)
  exact ⟨by rw [← Nat.add_zero k, ← List.getElem?_drop, ← same]; rfl, by
    rw [← List.drop_drop, ← same]; rfl⟩

/-- A node below the new block has a failed check. -/
theorem ChainChoice.invalid (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y bs) (low : j ≤ bs.length)
    (bad : W (back S y j) &&& 12#64 ≠ 0#64) :
    ChainChoice G C S ks stored g (raise W (climb S y j) 8#64) 0#64 t cs := by
  have keep (x : Word) (bit : W x &&& 12#64 ≠ 0#64) :
      raise W (climb S y j) 8#64 x &&& 12#64 ≠ 0#64 := by
    unfold raise
    split_ifs
    · exact bits_set _ (.inr rfl)
    · exact bit
  refine h.next h.tip h.valid le_rfl keep (fun x bit => .inl ?_) (fun x bit => ?_)
    fun bs' one _ => ⟨j, by rwa [one.unique known], keep _ bad⟩
  · unfold raise at bit
    split_ifs at bit
    · rwa [bits_failed _ (.inr rfl)] at bit
    · exact bit
  · by_cases mem : x ∈ climb S y j
    · obtain ⟨i, lt, rfl⟩ := mem_climb.mp mem
      exact .inr fun bs' one => known.refuted (h.failed _ _ (known.drop low) bad) lt.le low one
    · rw [raise_out mem] at bit
      exact .inl bit

/-- An entry of the branch. -/
theorem climb_at {i : Nat} (at_ : (climb S y n)[i]? = some x) :
    i < n ∧ back S y (n - 1 - i) = x := by
  have lt : i < n := by
    by_contra ge
    rw [List.getElem?_eq_none (by rw [length_climb]; omega)] at at_
    cases at_
  exact ⟨lt, by simpa [climb, lt] using at_⟩

/-- The function checkConnectBlock accepts the last blocks of the branch. -/
theorem passing_get {i : Nat} (pass : Passing C (bs.take n).reverse (bs.drop n) k)
    (le : n ≤ bs.length) (low : n - k ≤ i) (lt : i < n) (at_ : bs[i]? = some B) :
    C.accepts (C.after (bs.drop (i + 1))) B := by
  have size : (bs.take n).length = n := List.length_take_of_le le
  have here : (bs.take n).reverse[n - 1 - i]? = some B := by
    rw [List.getElem?_reverse (by omega), size, List.getElem?_take_of_lt (by omega),
      show n - 1 - (n - 1 - i) = i by omega, at_]
  have := pass (n - 1 - i) B (by omega) here
  rwa [branch_below le (by omega), show n - (n - 1 - i) = i + 1 by omega] at this

/-- The status behind a refused block. A node has a new bit for a failed check, or only the bits
for valid blocks can be new. -/
theorem refuse_cases (W : Word → Word) (ws : List Word) (k : Nat) (v x : Word) :
    ((x ∈ ws.drop (k + 1) ∨ x = v) ∧ Chain.refuse W ws k v x &&& 12#64 ≠ 0#64 ∧
      Chain.refuse W ws k v x &&& 2#64 = raise W (ws.take k) 2#64 x &&& 2#64) ∨
    x ≠ v ∧ Chain.refuse W ws k v x = raise W (ws.take k) 2#64 x := by
  have inner : (x = v ∧ withFlag (raise W (ws.take k) 2#64) v 4#64 x =
      (raise W (ws.take k) 2#64 x ||| 4#64) &&& 255#64) ∨
      x ≠ v ∧ withFlag (raise W (ws.take k) 2#64) v 4#64 x = raise W (ws.take k) 2#64 x := by
    rw [withFlag, Function.update_apply]
    split_ifs with eq
    · exact .inl ⟨eq, by rw [eq]⟩
    · exact .inr ⟨eq, rfl⟩
  have same : withFlag (raise W (ws.take k) 2#64) v 4#64 x &&& 2#64 =
      raise W (ws.take k) 2#64 x &&& 2#64 := by
    rcases inner with ⟨-, eq⟩ | ⟨-, eq⟩
    · rw [eq, bits_failed _ (.inl rfl)]
    · rw [eq]
  rw [Chain.refuse]
  generalize withFlag (raise W (ws.take k) 2#64) v 4#64 = U at inner same
  rw [raise]
  split_ifs with mem
  · exact .inl ⟨.inl mem, bits_set _ (.inr rfl), by rw [bits_failed _ (.inr rfl), same]⟩
  · rcases inner with ⟨eq, value⟩ | eq
    · exact .inl ⟨.inr eq, by rw [value]; exact bits_set _ (.inl rfl), same⟩
    · exact .inr eq

/-- The function checkConnectBlock refuses a block of the branch. -/
theorem ChainChoice.refuse (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y bs) (le : n ≤ bs.length)
    (here : (climb S y n)[k]? = some v) (block : (bs.take n).reverse[k]? = some B)
    (pass : Passing C (bs.take n).reverse (bs.drop n) k)
    (no : ¬C.accepts (C.after (((bs.take n).reverse.take k).reverse ++ bs.drop n)) B) :
    ChainChoice G C S ks stored g (Chain.refuse W (climb S y n) k v) 0#64 t cs := by
  obtain ⟨lt, rfl, at_⟩ := climb_get here block le
  rw [branch_below le lt.le, show n - k = n - 1 - k + 1 by omega] at no
  have bad : Refuted C (bs.drop (n - 1 - k)) := ⟨0, B, by rw [List.getElem?_drop]; exact at_, by
    rwa [List.drop_drop]⟩
  have above {x : Word} (mem : x ∈ (climb S y n).drop (k + 1)) :
      ∃ i, i < n - 1 - k ∧ back S y i = x := by
    obtain ⟨i, eq⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_drop] at eq
    obtain ⟨low, eq⟩ := climb_at eq
    exact ⟨_, by omega, eq⟩
  have old (x : Word) : raise W ((climb S y n).take k) 2#64 x &&& 12#64 = W x &&& 12#64 := by
    unfold raise
    split_ifs
    · exact bits_valid _
    · rfl
  have keep (x : Word) (bit : W x &&& 12#64 ≠ 0#64) :
      Chain.refuse W (climb S y n) k (back S y (n - 1 - k)) x &&& 12#64 ≠ 0#64 := by
    rcases refuse_cases W (climb S y n) k (back S y (n - 1 - k)) x with ⟨-, set, -⟩ | ⟨-, eq⟩
    · exact set
    · rwa [eq, old]
  refine h.next h.tip h.valid le_rfl keep (fun x bit => ?_) (fun x bit => ?_) fun bs' one _ =>
    ⟨n - 1 - k, by rw [one.unique known]; omega, ?_⟩
  · have bit : raise W ((climb S y n).take k) 2#64 x &&& 2#64 ≠ 0#64 := by
      rcases refuse_cases W (climb S y n) k (back S y (n - 1 - k)) x with ⟨-, -, eq⟩ | ⟨-, eq⟩
      · rwa [eq] at bit
      · rwa [eq] at bit
    by_cases mem : x ∈ (climb S y n).take k
    · obtain ⟨i, eq⟩ := List.mem_iff_getElem?.mp mem
      have low : i < k := by
        by_contra ge
        rw [List.getElem?_take_eq_none (by omega)] at eq
        cases eq
      rw [List.getElem?_take_of_lt low] at eq
      obtain ⟨lt', rfl⟩ := climb_at eq
      refine .inr fun B' l one => ?_
      obtain ⟨at', rest⟩ := known.entry (by omega) one
      exact rest ▸ passing_get pass le (by omega) (by omega) at'
    · rw [raise_out mem] at bit
      exact .inl bit
  · rcases refuse_cases W (climb S y n) k (back S y (n - 1 - k)) x with
      ⟨mem | rfl, -, -⟩ | ⟨-, eq⟩
    · obtain ⟨i, low, rfl⟩ := above mem
      exact .inr fun bs' one => known.refuted bad low.le (by omega) one
    · exact .inr fun bs' one => known.refuted bad le_rfl (by omega) one
    · rw [eq, old] at bit
      exact .inl bit
  · rcases refuse_cases W (climb S y n) k (back S y (n - 1 - k)) (back S y (n - 1 - k)) with
      ⟨-, set, -⟩ | ⟨ne, -⟩
    · exact set
    · exact absurd rfl ne

/-- The function checkConnectBlock accepts all blocks of the branch. -/
theorem ChainChoice.switch (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y bs) (le : n ≤ bs.length)
    (pass : Passing C (bs.take n).reverse (bs.drop n) n) (rest : Accepted C (bs.drop n))
    (more : chainWork (C.after cs).headers ≤ chainWork (C.after bs).headers) :
    ChainChoice G C S ks stored g (raise W (climb S y n) 2#64) 0#64 y bs := by
  have all : Accepted C bs := fun i B at_ => by
    rcases Nat.lt_or_ge i n with lt | ge
    · exact passing_get pass le (by omega) lt at_
    · have := rest (i - n) B (by rwa [List.getElem?_drop, Nat.add_sub_cancel' ge])
      rwa [List.drop_drop, show n + (i - n + 1) = i + 1 by omega] at this
  have old (x : Word) : raise W (climb S y n) 2#64 x &&& 12#64 = W x &&& 12#64 := by
    unfold raise
    split_ifs
    · exact bits_valid _
    · rfl
  refine h.next known all more (fun x bit => (old x).symm ▸ bit) (fun x bit => ?_)
    (fun x bit => .inl (old x ▸ bit)) fun bs' one lt => ?_
  · by_cases mem : x ∈ climb S y n
    · obtain ⟨i, lt, rfl⟩ := mem_climb.mp mem
      refine .inr fun B l one => ?_
      obtain ⟨at_, rest⟩ := known.entry (by omega) one
      exact rest ▸ all i B at_
    · rw [raise_out mem] at bit
      exact .inl bit
  · rw [one.unique known] at lt
    exact absurd lt (Nat.lt_irrefl _)

/-- The function checkConnectBlock refuses a block on top of the best chain. -/
theorem ChainChoice.refuse_top (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y (B :: cs)) (no : ¬C.accepts (C.after cs) B) :
    ChainChoice G C S ks stored g (withFlag W y 4#64) 0#64 t cs := by
  have := h.refuse (n := 1) (k := 0) known (by simp) (v := y) (B := B) rfl rfl
    (fun j _ lt => absurd lt (Nat.not_lt_zero _)) no
  have eq : Chain.refuse W (climb S y 1) 0 y = withFlag W y 4#64 := by
    rw [Chain.refuse, List.take_zero, raise_nil]
    exact raise_nil
  rwa [eq] at this

/-- The function checkConnectBlock accepts a block on top of the best chain. -/
theorem ChainChoice.extend (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g y (B :: cs)) (yes : C.accepts (C.after cs) B) :
    ChainChoice G C S ks stored g (withFlag W y 2#64) 0#64 y (B :: cs) := by
  have := h.switch (n := 1) known (by simp) (fun j B' lt at_ => by
    obtain rfl : j = 0 := by omega
    obtain rfl : B = B' := Option.some.inj at_
    exact yes) h.valid (work_drop (k := 1) (bs := B :: cs) (by simp))
  have eq : raise W (climb S y 1) 2#64 = withFlag W y 2#64 := by
    have := raise_push (W := W) (xs := []) (v := y) (b := 2#64) (List.not_mem_nil)
    rw [raise_nil] at this
    exact this.symm
  rwa [eq] at this

end BtcLean.Impl.ISA.RV64.Chain
