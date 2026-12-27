import BtcLean.Impl.ISA.BlockImages.CoreActiveAMD64
import BtcLean.Impl.ISA.RV64.Chain.Active.ChainGrow
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The growth of the active chain in Core on x86-64

  Checked claims:
  * `leads_chainGrow`: `_M_default_append` adds null pointers to the end of a vector of pointers. It
    moves the vector to a new block if the old block is too short.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ChainGrown EntriesAt EntryVector Since Unused add_sub_cancel_word
  apart_ne changes_copy changes_frozen entries_between entries_eight entries_grown entries_pred
  entries_two entries_zero fixed_copy granted_own grownSize keeps_copy owned_front owned_slice
  part_slice slice_apart taken_part unused_grant zeros_front)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs c a k : Word} {cap n : Nat}
  {xs : List Word} {m heap : Memory} {r u : Nat → Word} {f g : Flags}

/-- The code and the saved registers. The word `k` is in a slot of the frame. -/
private def GrowSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) (k : Word) :
    Prop :=
  Linked p CoreActiveAMD64.image heap ∧ readLE heap (r 4) 8 = readLE m (r 4) 8 ∧
    readLE heap (r 4 - 8#64) 8 = r 15 ∧ readLE heap (r 4 - 16#64) 8 = r 14 ∧
    readLE heap (r 4 - 24#64) 8 = r 13 ∧ readLE heap (r 4 - 32#64) 8 = r 12 ∧
    readLE heap (r 4 - 40#64) 8 = r 5 ∧ readLE heap (r 4 - 48#64) 8 = r 3 ∧
    readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8 ∧ readLE heap (r 4 - 80#64) 8 = k

/-- They survive a step that keeps the frame. -/
private theorem GrowSaved.copied {mid : Memory} (saved : GrowSaved p fs r m mid k)
    (host : Host p lib fs) (same : Frozen (user p) mid heap)
    (frame : Copy mid heap (r 4 - 80#64) (r 4 - 80#64) 88) : GrowSaved p fs r m heap k := by
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg, slot⟩ := saved
  have guard := fixed_copy (p := user p) same host.guardFixed
  exact ⟨code.frozen same, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by x_fact⟩

/-- The registers of the function. -/
private def GrowRegs (c : Word) (r u : Nat → Word) : Prop :=
  u 4 = r 4 - 88#64 ∧ u 5 = c ∧ Forward u

/-- The last new entry is the only one. -/
private theorem last_one (small : n < 2 ^ 60) : BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0 := by
  refine ⟨fun is => ?_, fun is => by rw [is]⟩
  have := congrArg BitVec.toNat is
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- The size of the array without its first new entry. -/
private theorem rest_size {v w x : Word} : a + (w + (8#64 + (v + x) <<< 3)) - (a + w) +
    18446744073709551608#64 = (v + x) <<< 3 := by bv_decide

/-- What the caller provides. -/
private def GrowSite (p : Permissions) (H : Heap (UserData p)) (c a : Word) (cap n : Nat)
    (xs : List Word) (r : Nat → Word) (m : Memory) : Prop :=
  Canonical (readLE m (r 4) 8) ∧ Shown (reads p) 8 (r 4, 8) ∧
    Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4200) ∧ H.Owned m (r 4 - 4200#64) 4208 ∧
    EntryVector (user p) H c a cap xs m ∧ Apart (r 4 - 4200#64, 4208) (c, 24) ∧
    Apart (r 4 - 4200#64, 4208) (a, 8 * cap) ∧ grownSize xs (n + 1) ≤ largeLimit

/-- What the function may change apart from the old block. -/
abbrev growParts (c : Word) (r : Nat → Word) : List (Word × Nat) :=
  [(c, 24), (r 4 - 4200#64, 4200)]

/-- The goal of the function. -/
private abbrev GrowDone (p : Permissions) (H : Heap (UserData p)) (c a : Word) (cap n : Nat)
    (xs : List Word) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64ChainGrowBase, r, f, m, fs⟩ ((a, 8 * cap) :: growParts c r) fun _ fin =>
    ChainGrown (user p) H c a cap xs (n + 1) (growParts c r) m fin

set_option maxRecDepth 65536 in
/-- The epilogue. -/
private theorem grow_exit (host : Host p lib fs) (site : GrowSite p H c a cap n xs r m)
    (saved : GrowSaved p fs r m heap k) (regs : GrowRegs c r u)
    (grown : ChainGrown (user p) H c a cap xs (n + 1) (growParts c r) m heap) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 245#64, u, g, heap, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg, _⟩ := saved
  obtain ⟨link, top, stack, _⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  obtain ⟨u4, u5, df⟩ := regs
  have code' := code .chainGrow
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact)
    grown.choose_spec.choose_spec.2.2.keeps grown

set_option maxRecDepth 65536 in
/-- The new entries are null. The function stores the new end of the vector and returns. -/
private theorem grow_filled {fin : Memory} (host : Host p lib fs)
    (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 4 - 4200#64, 4200)] 0 m heap) (saved : GrowSaved p fs r m heap k)
    (space : xs.length + (n + 1) ≤ cap) (regs : GrowRegs c r u)
    (u1 : u 1 = a + BitVec.ofNat 64 (8 * (xs.length + (n + 1))))
    (stores : Changes [(a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)),
      (r 4 - 4200#64, 4112)] heap fin) (same : Frozen (user p) heap fin)
    (zeros : Zeros fin (a + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1))) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 335#64, u, g, fin, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  have ⟨link, top, stack, stackTaken, vector, one, two, small⟩ := site
  have limit := vector.small
  unfold largeLimit at limit
  have object : Owned (reads p) (writes p) 8 (c, 24) := vector.object
  replace saved := saved.copied host same (changes_copy stores (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(two.symm.mono (part_slice (by omega))).mono_right (by region), by region⟩))
  obtain ⟨u4, u5, df⟩ := regs
  have ⟨code, _⟩ := id saved
  have code' := code .chainGrow
  x_run code' 245
  refine leads_pause (known := fun e => Changes [(c + 8#64, 8)] fin e ∧
    readLE e (c + 8#64) 8 = a + BitVec.ofNat 64 (8 * (xs.length + (n + 1))))
    ⟨by region, by x_fact⟩ ?_
  rintro e ⟨last, value⟩
  have low : Part (r 4 - 4200#64, 4112) (r 4 - 4200#64, 4200) := .head (by decide)
  have wide : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have block : Part (a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)) (a, 8 * cap) :=
    part_slice (by omega)
  have field : Part (c + 8#64, 8) (c, 24) := by region
  replace saved := saved.copied host (changes_frozen (p := user p) last (by simpa using by region))
    (changes_copy last (List.forall_mem_singleton.mpr
      ((one.symm.mono field).mono_right (by region))))
  replace zeros : Zeros e (a + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1)) := fun i lt =>
    (changes_copy last (List.forall_mem_singleton.mpr
      ((vector.gap.mono field).mono_right block)) i lt).trans (zeros i lt)
  have used := first.owned (taken_part stackTaken wide)
  obtain ⟨vector, step⟩ := (vector.past first (List.forall_mem_singleton.mpr (one.mono wide))
    (List.forall_mem_singleton.mpr (two.mono wide)) (by simp)).extended
      (T := (r 4 - 4200#64, 4200)) space
      ((stores.parts (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨⟨_, .head _, .refl⟩, ⟨_, .tail _ (.tail _ (.head _)), low⟩⟩)).trans (last.parts
          (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))) (one.mono wide)
            (two.mono wide) used zeros value
  exact grow_exit host site saved ⟨u4, u5, df⟩ ⟨a, cap, vector, .inl ⟨rfl, rfl⟩,
    Since.loose (gone := [(a, 8 * cap)]) (((first.parts (List.forall_mem_singleton.mpr
      ⟨_, .tail _ (.tail _ (.head _)), .refl⟩)).trans step (by simp) fun q mem =>
        .inl ⟨q, mem, .refl⟩).less (Nat.zero_le _))⟩

set_option maxRecDepth 65536 in
/-- The old block has room for the new entries. -/
private theorem grow_there (host : Host p lib fs) (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 4 - 4200#64, 4200)] 0 m heap) (saved : GrowSaved p fs r m heap k)
    (space : xs.length + (n + 1) ≤ cap) (regs : GrowRegs c r u)
    (u3 : u 3 = BitVec.ofNat 64 (n + 1)) (u2 : u 2 = a + BitVec.ofNat 64 (8 * xs.length)) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 288#64, u, g, heap, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  have ⟨link, top, stack, stackTaken, vector, one, two, small⟩ := site
  have limit := vector.small
  unfold largeLimit at limit
  have place : Owned (reads p) (writes p) 8 _ := vector.cell (i := xs.length) (by omega)
  have ⟨code, _⟩ := id saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨u4, u5, df⟩ := id regs
  have code' := code .chainGrow
  x_run code' 335
  by_cases single : n = 0
  · subst single
    rw [ite_eq_left ((last_one (by decide)).mpr rfl)]
    refine leads_pause (known := fun e =>
      Changes [(a + BitVec.ofNat 64 (8 * xs.length), 8)] heap e ∧
        readLE e (a + BitVec.ofNat 64 (8 * xs.length)) 8 = 0#64) ⟨by region, by x_fact; rfl⟩ ?_
    rintro e ⟨stores, zero⟩
    exact grow_filled host site first saved space ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩))
      (changes_frozen (p := user p) stores (List.forall_mem_singleton.mpr place.write))
      (zeros_front zero fun _ lt => absurd lt (Nat.not_lt_zero _))
  · rw [ite_eq_right fun is => single ((last_one (by omega)).mp is)]
    have next : a + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
        a + BitVec.ofNat 64 (8 * xs.length + 8) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
    have tail : Owned (reads p) (writes p) 1
        (a + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact owned_slice vector.own (by omega)
    have inside : Part (a + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n)
        (a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)) :=
      part_slice (o := 8) (by omega)
    have low : Apart (r 4 - 4192#64, 4104) (a + BitVec.ofNat 64 (8 * xs.length), 8) :=
      (two.mono (by region)).mono_right (part_slice (by omega))
    have off : Apart (r 4 - 4192#64, 4104) (a + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact (two.mono (by region)).mono_right (part_slice (by omega))
    x_run code'
    rw [rest_size, entries_pred, entries_eight, ← BitVec.add_assoc a]
    refine leads_pause (known := fun e =>
      Changes [(a + BitVec.ofNat 64 (8 * xs.length), 8), (r 4 - 96#64, 8)] heap e ∧
      readLE e (a + BitVec.ofNat 64 (8 * xs.length)) 8 = 0#64 ∧
      readLE e (r 4 - 96#64) 8 = 4639609#64) ⟨by region, by x_fact; rfl, by x_fact⟩ ?_
    clear code code'
    rintro mid ⟨stores, null, ret⟩
    have code := saved.1.frozen (changes_frozen (p := user p) stores (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨place.write, by region⟩))
    x_call (leads_clear (n := 8 * n) (be := 1) bytes (small := by omega)) with q out changes answer
    obtain ⟨q0, zeros⟩ := answer
    have code' := code .chainGrow
    x_run code' 335
    have total : Changes [(a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)),
        (r 4 - 4200#64, 4112)] heap out := by
      refine (stores.parts ?_).trans (changes.parts ?_) <;>
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      · exact ⟨⟨_, .head _, .head (by omega)⟩, ⟨_, .tail _ (.head _), by region⟩⟩
      · exact ⟨⟨_, .head _, by simpa only [BitVec.add_assoc] using inside⟩,
          ⟨_, .tail _ (.head _), by region⟩⟩
    refine grow_filled host site first saved space ⟨by x_fact, by x_fact, by x_fact⟩ ?_ total
      (changes_frozen (p := user p) total ?_) (zeros_front ?_ ?_)
    · refine Eq.trans (by x_fact) (congrArg (a + ·) (?_ : BitVec.ofNat 64 (8 * xs.length) +
        (8#64 + BitVec.ofNat 64 (8 * n)) = _))
      rw [show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1
      omega
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      have all : Owned (reads p) (writes p) 1 (a + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)) :=
        owned_slice vector.own (by omega)
      exact ⟨all.write, by region⟩
    · have copy : Copy mid out (a + BitVec.ofNat 64 (8 * xs.length))
          (a + BitVec.ofNat 64 (8 * xs.length)) 8 := changes_copy changes (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, (two.mono (by region)).mono_right (part_slice (by omega))⟩
        rw [← BitVec.add_assoc a, next]
        exact slice_apart (by omega) (by omega))
      exact (read_copied copy).trans null
    · simpa only [BitVec.add_assoc] using zeros

/-- The function holds a new block of `k` bytes at `b`. The memory was `m` at the start. -/
private def NewBlock (p : Permissions) (H : Heap (UserData p)) (b : Word) (k : Nat)
    (m heap : Memory) : Prop :=
  Owned (reads p) (writes p) 16 (b, k) ∧ b ≠ 0#64 ∧ Unused H m (b, k) ∧ H.block heap b k

set_option maxRecDepth 65536 in
/-- The new block has all entries, and the old one is returned. -/
private theorem grow_renewed {b : Word} (host : Host p lib fs)
    (site : GrowSite p H c a cap n xs r m)
    (since : Since H [(a, 8 * cap)] [(r 4 - 4200#64, 4200)] (units (grownSize xs (n + 1))) m heap)
    (saved : GrowSaved p fs r m heap (BitVec.ofNat 64 (xs.length + (n + 1))))
    (block : NewBlock p H b (grownSize xs (n + 1)) m heap)
    (entries : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) heap) (regs : GrowRegs c r u)
    (u13 : u 13 = b) (u12 : u 12 = b + BitVec.ofNat 64 (grownSize xs (n + 1))) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 223#64, u, g, heap, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  have ⟨link, top, stack, stackTaken, vector, one, two, small⟩ := site
  have object : Owned (reads p) (writes p) 8 (c, 24) := vector.object
  have taken := vector.taken
  obtain ⟨own, nonzero, fresh, live⟩ := block
  obtain ⟨u4, u5, df⟩ := regs
  have ⟨code, _, _, _, _, _, _, _, _, slot⟩ := id saved
  have code' := code .chainGrow
  x_run code' 245
  rw [entries_eight]
  have wide : Changes [(c, 24)] heap (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 heap c b) (c + 16#64) (b + BitVec.ofNat 64 (grownSize xs (n + 1))))
        (c + 8#64) (b + BitVec.ofNat 64 (8 * (xs.length + (n + 1))))) := by region
  refine leads_pause (known := fun e => Changes [(c, 24)] heap e ∧ readLE e c 8 = b ∧
    readLE e (c + 8#64) 8 = b + BitVec.ofNat 64 (8 * (xs.length + (n + 1))) ∧
    readLE e (c + 16#64) 8 = b + BitVec.ofNat 64 (grownSize xs (n + 1)))
    ⟨wide, by x_fact, by x_fact, by x_fact⟩ ?_
  clear wide code code'
  rintro e ⟨stores, first, last, edge⟩
  replace saved := saved.copied host (changes_frozen (p := user p) stores
    (by simpa using object.write)) (changes_copy stores (List.forall_mem_singleton.mpr
      (one.symm.mono_right (by region))))
  have here : H.Owned heap c 24 := fun i lt => since.used _ (taken i lt)
    (List.forall_mem_singleton.mpr (vector.gap.symm.reads i lt))
  have step : Since H [] [(c, 24)] 0 heap e :=
    .changes stores (List.forall_mem_singleton.mpr here)
  have gap := fresh.apart taken
  have total := ((since.parts (T := growParts c r) (List.forall_mem_singleton.mpr
    ⟨_, .tail _ (.head _), .refl⟩)).after step (List.forall_mem_singleton.mpr
      (.inl ⟨_, .head _, .refl⟩)))
  refine grow_exit host site saved ⟨by x_fact, by x_fact, by x_fact⟩ ⟨b,
    xs.length + max xs.length (n + 1), ⟨object, step.owned here, first, ?_, edge, ?_, small,
      ⟨⟨?_, own.read⟩, own.write⟩,
      .inr ⟨by omega, nonzero, step.blocks _ _ ?_ nonzero live (by simp)⟩, gap.symm,
      entries.copied (changes_copy stores (List.forall_mem_singleton.mpr (gap.symm.mono_right
        (.head ?_))))⟩, .inr fresh, total⟩
  · rwa [List.length_append, List.length_replicate]
  · rw [List.length_append, List.length_replicate]
    omega
  · have := own.aligned
    dsimp only at this ⊢
    omega
  · omega
  · rw [List.length_append, List.length_replicate, grownSize]
    omega

set_option maxRecDepth 65536 in
/-- The function returns the old block. -/
private theorem grow_freed {b : Word} (host : Host p lib fs)
    (cover : lib.Covers (heapLibrary (native H)))
    (site : GrowSite p H c a cap n xs r m) (some : 0 < cap)
    (since : Since H [] [(r 4 - 4200#64, 4200)] (units (grownSize xs (n + 1))) m heap)
    (saved : GrowSaved p fs r m heap (BitVec.ofNat 64 (xs.length + (n + 1))))
    (block : NewBlock p H b (grownSize xs (n + 1)) m heap)
    (entries : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) heap) (regs : GrowRegs c r u)
    (u6 : u 6 = BitVec.ofNat 64 (8 * cap)) (u13 : u 13 = b)
    (u12 : u 12 = b + BitVec.ofNat 64 (grownSize xs (n + 1))) (u15 : u 15 = a) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 397#64, u, g, heap, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  have ⟨link, top, stack, stackTaken, vector, one, two, small⟩ := site
  have limit := vector.small
  unfold largeLimit at limit
  obtain ⟨own, nonzero, fresh, live⟩ := id block
  have ⟨u4, u5, df⟩ := id regs
  have ⟨code, _⟩ := id saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨real, old⟩ : a ≠ 0#64 ∧ H.block m a (8 * cap) := by
    rcases vector.live with ⟨none, _⟩ | ⟨_, real, old⟩
    · exact absurd none some.ne'
    · exact ⟨real, old⟩
  have wide : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have code' := code .chainGrow
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 96#64, 8)] heap e ∧
    readLE e (r 4 - 96#64) 8 = 4639685#64) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro e ⟨push, ret⟩
  have still : Frozen (user p) heap e := changes_frozen (p := user p) push
    (by simpa using by region)
  have first : Since H [] [(r 4 - 4200#64, 4200)] 0 heap e :=
    .changes (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      (List.forall_mem_singleton.mpr (since.owned (taken_part stackTaken wide)))
  have code := saved.1.frozen still
  replace since := since.trans first (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  rw [Nat.add_zero] at since
  have live' : H.block e b (grownSize xs (n + 1)) :=
    first.blocks _ _ (by unfold grownSize; omega) nonzero live (by simp)
  have old' : H.block e a (8 * cap) := since.blocks _ _ (by omega) real old (by simp)
  x_heap (leads_delete (n := 8 * cap) cover (small := by omega)) with q out same kept' release
  have low : Part (r 4 + 18446744073709547424#64, 4096) (r 4 - 4200#64, 4200) := by region
  have frame : Part (r 4 - 80#64, 88) (r 4 - 4200#64, 4208) := by region
  have used := Heap.block_owned (H := H) (m := m) old
  have gap := fresh.apart used
  have other : b ≠ a := apart_ne gap (by unfold grownSize; omega) (by omega)
  replace saved := (saved.copied host still (changes_copy push (by simpa using by region))).copied
    host same (keeps_copy kept' (taken_part (since.owned stackTaken) frame) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨two.symm.mono_right frame, by region⟩))
  have whole : 8 * (xs ++ List.replicate (n + 1) 0#64).length ≤ grownSize xs (n + 1) := by
    rw [List.length_append, List.length_replicate, grownSize]
    omega
  have head : Part (b, 8 * (xs ++ List.replicate (n + 1) 0#64).length)
    (b, grownSize xs (n + 1)) := .head whole
  have lone := (fresh.apart stackTaken).symm
  replace entries := (entries.copied (changes_copy push (List.forall_mem_singleton.mpr
    ((lone.mono (by region)).mono_right head)))).copied (keeps_copy kept'
      ((Heap.block_owned live').head _ whole) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨gap.symm.mono_right head, (lone.mono (low.trans wide)).mono_right head⟩))
  have code' := code .chainGrow
  x_run code' 223
  exact grow_renewed host site (since.before (.release release) (List.forall_mem_singleton.mpr
    ⟨_, .head _, low⟩)) saved ⟨own, nonzero, fresh, release.blocks _ _ live' other⟩ entries
      ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The function copies the old entries and returns the old block. -/
private theorem grow_copied {b : Word} (host : Host p lib fs)
    (cover : lib.Covers (heapLibrary (native H)))
    (site : GrowSite p H c a cap n xs r m)
    (since : Since H [] [(r 4 - 4200#64, 4200)] (units (grownSize xs (n + 1))) m heap)
    (saved : GrowSaved p fs r m heap (BitVec.ofNat 64 (xs.length + (n + 1))))
    (block : NewBlock p H b (grownSize xs (n + 1)) m heap)
    (zeros : Zeros heap (b + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1)))
    (regs : GrowRegs c r u) (u13 : u 13 = b) (u14 : u 14 = BitVec.ofNat 64 (8 * xs.length))
    (u12 : u 12 = b + BitVec.ofNat 64 (grownSize xs (n + 1))) (u15 : u 15 = a) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 205#64, u, g, heap, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  have ⟨link, top, stack, stackTaken, vector, one, two, small⟩ := site
  have limit := vector.small
  unfold largeLimit at limit
  obtain ⟨own, nonzero, fresh, live⟩ := id block
  have ⟨u4, u5, df⟩ := id regs
  have ⟨code, _⟩ := id saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .chainGrow
  have wide : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have past {heap : Memory} (since : Since H [] [(r 4 - 4200#64, 4200)]
      (units (grownSize xs (n + 1))) m heap) := vector.past since
    (List.forall_mem_singleton.mpr (one.mono wide)) (List.forall_mem_singleton.mpr (two.mono wide))
      (by simp)
  have edge := (past since).edge
  have object : Owned (reads p) (writes p) 8 (c, 24) := vector.object
  have fit := vector.fit
  have small' : xs.length < 2 ^ 60 := by
    unfold grownSize largeLimit at small
    omega
  x_run code' 214 376
  by_cases some : xs.length = 0
  · rw [ite_eq_left (by rw [some])]
    have old : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) heap := by
      refine entries_grown vector.items (fun i lt => ?_) zeros
      rw [some] at lt
      exact absurd lt (Nat.not_lt_zero i)
    x_run code' 223 416
    rcases vector.live with ⟨none, is⟩ | ⟨some, real, _⟩
    · rw [ite_eq_left is]
      subst none
      exact grow_renewed host site (Since.loose (gone := [(a, 8 * 0)]) (since.parts
        (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), .refl⟩))) saved block old
          ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact)
    · rw [ite_eq_right real]
      x_run code' 397
      rw [add_sub_cancel_word]
      exact grow_freed host cover site some since saved block old ⟨by x_fact, by x_fact, by x_fact⟩
        (by x_fact) (by x_fact) (by x_fact) (by x_fact)
  · rw [ite_eq_right fun is => some (by
      have := (entries_zero (by omega)).mp is
      omega)]
    have sized : 8 * xs.length ≤ 8 * cap := by omega
    have whole : 8 * xs.length ≤ grownSize xs (n + 1) := by
      unfold grownSize
      omega
    have source : Shown (reads p) 8 (a, 8 * xs.length) := vector.chain.array
    have target : Owned (reads p) (writes p) 16 (b, 8 * xs.length) := owned_front own whole
    have low : Part (r 4 - 4192#64, 4104) (r 4 - 4200#64, 4200) := by region
    have frame : Part (r 4 - 80#64, 88) (r 4 - 4200#64, 4208) := by region
    have lone := (fresh.apart stackTaken).symm
    have one' : Apart (r 4 - 4192#64, 4104) (a, 8 * xs.length) :=
      (two.mono (low.trans wide)).mono_right (.head sized)
    have two' : Apart (r 4 - 4192#64, 4104) (b, 8 * xs.length) :=
      (lone.mono (low.trans wide)).mono_right (.head whole)
    have items := (past since).items
    x_run code'
    refine leads_pause (known := fun e => Changes [(r 4 - 96#64, 8)] heap e ∧
      readLE e (r 4 - 96#64) 8 = 4639670#64) ⟨by region, by x_fact⟩ ?_
    clear code code'
    rintro e ⟨push, ret⟩
    have still : Frozen (user p) heap e := changes_frozen (p := user p) push
      (by simpa using by region)
    have code := saved.1.frozen still
    replace items : EntriesAt a xs e := items.copied (changes_copy push
      (List.forall_mem_singleton.mpr (one'.mono (by region))))
    x_call (leads_move (n := 8 * xs.length) bytes (small := by omega)) with q out changes answer
    obtain ⟨q0, copied⟩ := answer
    have total : Changes [(b, 8 * xs.length), (r 4 - 4192#64, 4104)] heap out := by
      refine (push.parts (List.forall_mem_singleton.mpr
        ⟨_, .tail _ (.head _), by region⟩)).trans (changes.parts ?_)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, .head _, .refl⟩, ⟨_, .tail _ (.head _), by region⟩⟩
    have writes : Since H [] [(b, 8 * xs.length), (r 4 - 4192#64, 4104)] 0 heap out := by
      refine .changes total ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨taken_part (Heap.block_owned live) (.head whole),
        taken_part (since.owned stackTaken) (low.trans wide)⟩
    replace since := since.trans writes (by simp) (T := _) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inr fun x hit => fresh x ((Part.head whole) x hit), .inl ⟨_, .head _, low⟩⟩)
    replace saved := saved.copied host (changes_frozen (p := user p) total (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨target.write, by region⟩)) (changes_copy total (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨(lone.symm.mono (.head whole)).mono_right frame, by region⟩))
    have rest : Zeros out (b + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1)) := fun i lt =>
      (changes_copy total (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, (lone.mono (low.trans wide)).mono_right
          (part_slice (by unfold grownSize; omega))⟩
        have := slice_apart (a := b) (o := 0) (k := 8 * xs.length) (q := 8 * xs.length)
          (j := 8 * (n + 1)) (by omega) (by unfold grownSize largeLimit at small; omega)
        rw [BitVec.add_zero] at this
        exact this.symm) i lt).trans (zeros i lt)
    have items : EntriesAt b (xs ++ List.replicate (n + 1) 0#64) out :=
      entries_grown items copied rest
    replace live := writes.blocks _ _ (by omega) nonzero live (by simp)
    have edge := (past since).edge
    have code' := code .chainGrow
    x_run code' 397
    rw [add_sub_cancel_word]
    exact grow_freed host cover site (by omega) since saved ⟨own, nonzero, fresh, live⟩ items
      ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact) (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The function requests the new block and clears the new entries. -/
private theorem grow_new (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 4 - 4200#64, 4200)] 0 m heap)
    (saved : GrowSaved p fs r m heap (BitVec.ofNat 64 (xs.length + (n + 1))))
    (room : ∃ k, H.room m (k + units (grownSize xs (n + 1)))) (regs : GrowRegs c r u)
    (u3 : u 3 = BitVec.ofNat 64 (n + 1)) (u14 : u 14 = BitVec.ofNat 64 (8 * xs.length))
    (u12 : u 12 = BitVec.ofNat 64 (grownSize xs (n + 1))) (u15 : u 15 = a) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 155#64, u, g, heap, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  have ⟨link, top, stack, stackTaken, vector, one, two, small⟩ := site
  have ⟨u4, u5, df⟩ := id regs
  have ⟨code, _⟩ := id saved
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .chainGrow
  have wide : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have part : Part (r 4 + 18446744073709547424#64, 4096) (r 4 - 4200#64, 4200) := by region
  have frame : Part (r 4 - 80#64, 88) (r 4 - 4200#64, 4208) := by region
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 96#64, 8)] heap e ∧
    readLE e (r 4 - 96#64) 8 = 4639443#64) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro e ⟨push, ret⟩
  have still : Frozen (user p) heap e := changes_frozen (p := user p) push
    (by simpa using by region)
  have before : Since H [] [(r 4 - 4200#64, 4200)] 0 heap e :=
    .changes (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      (List.forall_mem_singleton.mpr (first.owned (taken_part stackTaken wide)))
  replace first := first.trans before (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  replace saved := saved.copied host still (changes_copy push (by simpa using by region))
  have code := saved.1
  have taken : H.Owned e (r 4 + 18446744073709547424#64) 4096 :=
    taken_part (first.owned stackTaken) (part.trans wide)
  x_heap (leads_new (n := grownSize xs (n + 1)) cover (some := by unfold grownSize; omega)
    (room := room.imp fun _ all => first.room _ all)) with q out same kept grant
  obtain ⟨b, q0⟩ : ∃ b, q 0 = b := ⟨_, rfl⟩
  rw [q0] at grant
  have size : 8 * xs.length + 8 * (n + 1) ≤ grownSize xs (n + 1) := by
    unfold grownSize
    omega
  have own : Owned (reads p) (writes p) 16 _ := granted_own (p := user p) grant
  have wrap := grant.fits
  have step := first.trans (.grant grant) (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, part⟩))
  rw [Nat.zero_add] at step
  have fresh : Unused H m (b, grownSize xs (n + 1)) := (unused_grant grant).since first
  replace saved := saved.copied host same (keeps_copy kept (taken_part (first.owned stackTaken)
    frame) (List.forall_mem_singleton.mpr (by region)))
  have ⟨code, _⟩ := id saved
  have place : Owned (reads p) (writes p) 8 (b + BitVec.ofNat 64 (8 * xs.length), 8) :=
    ⟨⟨by
      have := own.aligned
      dsimp only at this ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, own.read.field _ 8 (by omega)⟩, own.write.field _ 8 (by omega)⟩
  have code' := code .chainGrow
  have lone := (fresh.apart stackTaken).symm
  have fill (v : Nat → Word) (g : Flags) (fin : Memory) (regs : GrowRegs c r v) (v13 : v 13 = b)
      (v14 : v 14 = BitVec.ofNat 64 (8 * xs.length))
      (v12 : v 12 = b + BitVec.ofNat 64 (grownSize xs (n + 1))) (v15 : v 15 = a)
      (stores : Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)),
        (r 4 - 4200#64, 4112)] out fin)
      (zeros : Zeros fin (b + BitVec.ofNat 64 (8 * xs.length)) (8 * (n + 1))) :
      Leads p lib ⟨coreAMD64ChainGrowBase + 205#64, v, g, fin, fs⟩
        (GrowDone p H c a cap n xs r f m fs) := by
    have inside : Part (b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1))
        (b, grownSize xs (n + 1)) := part_slice size
    have low : Part (r 4 - 4200#64, 4112) (r 4 - 4200#64, 4200) := .head (by decide)
    have more : Since H [] [(b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)),
        (r 4 - 4200#64, 4112)] 0 out fin := by
      refine .changes stores ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨taken_part (Heap.block_owned grant.live) inside,
        taken_part (step.owned stackTaken) (low.trans wide)⟩
    have same : Frozen (user p) out fin := changes_frozen (p := user p) stores (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨own.write.field _ _ size, by region⟩)
    refine grow_copied host cover site (step.trans more (by simp) ?_) (saved.copied host same
      (changes_copy stores ?_)) ⟨own, grant.nonzero, fresh, more.blocks _ _ (by omega)
        grant.nonzero grant.live (by simp)⟩ zeros regs v13 v14 v12 v15 <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    · exact ⟨.inr fun x hit => fresh x (inside x hit), .inl ⟨_, .head _, low⟩⟩
    · exact ⟨(lone.symm.mono inside).mono_right frame, by region⟩
  x_run code' 205
  by_cases single : n = 0
  · subst single
    rw [ite_eq_left ((last_one (by decide)).mpr rfl)]
    refine leads_pause (known := fun e => Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8)] out e ∧
      readLE e (b + BitVec.ofNat 64 (8 * xs.length)) 8 = 0#64) ⟨by region, by x_fact; rfl⟩ ?_
    rintro e ⟨stores, zero⟩
    exact fill _ _ _ ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩))
      (zeros_front zero fun _ lt => absurd lt (Nat.not_lt_zero _))
  · have few : n < 2 ^ 60 := by
      unfold grownSize largeLimit at small
      omega
    rw [ite_eq_right fun is => single ((last_one few).mp is)]
    have next : b + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
        b + BitVec.ofNat 64 (8 * xs.length + 8) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
    have tail : Owned (reads p) (writes p) 1
        (b + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact owned_slice own (by omega)
    have inside : Part (b + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n)
        (b + BitVec.ofNat 64 (8 * xs.length), 8 * (n + 1)) :=
      part_slice (o := 8) (by omega)
    have low : Part (r 4 - 4192#64, 4104) (r 4 - 4200#64, 4208) := by region
    have one : Apart (r 4 - 4192#64, 4104) (b + BitVec.ofNat 64 (8 * xs.length), 8) :=
      (lone.mono low).mono_right (part_slice (by omega))
    have off : Apart (r 4 - 4192#64, 4104) (b + BitVec.ofNat 64 (8 * xs.length) + 8#64, 8 * n) := by
      rw [next]
      exact (lone.mono low).mono_right (part_slice (by omega))
    x_run code'
    rw [entries_pred, entries_eight, ← BitVec.add_assoc b]
    refine leads_pause (known := fun e =>
      Changes [(b + BitVec.ofNat 64 (8 * xs.length), 8), (r 4 - 96#64, 8)] out e ∧
      readLE e (b + BitVec.ofNat 64 (8 * xs.length)) 8 = 0#64 ∧
      readLE e (r 4 - 96#64) 8 = 4639485#64) ⟨by region, by x_fact; rfl, by x_fact⟩ ?_
    clear code code'
    rintro mid ⟨stores, null, ret⟩
    have code := saved.1.frozen (changes_frozen (p := user p) stores (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨place.write, by region⟩))
    x_call (leads_clear (n := 8 * n) (be := 1) bytes (small := by omega)) with v fin changes answer
    obtain ⟨v0, zeros⟩ := answer
    refine fill _ _ _ ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) ?_ (zeros_front ?_ ?_)
    · refine (stores.parts ?_).trans (changes.parts ?_) <;>
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      · exact ⟨⟨_, .head _, .head (by omega)⟩, ⟨_, .tail _ (.head _), by region⟩⟩
      · exact ⟨⟨_, .head _, by simpa only [BitVec.add_assoc] using inside⟩,
          ⟨_, .tail _ (.head _), by region⟩⟩
    · have copy : Copy mid fin (b + BitVec.ofNat 64 (8 * xs.length))
          (b + BitVec.ofNat 64 (8 * xs.length)) 8 := changes_copy changes (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        refine ⟨?_, (lone.mono (by region)).mono_right (part_slice (by omega))⟩
        rw [← BitVec.add_assoc b, next]
        exact slice_apart (by omega) (by omega))
      exact (read_copied copy).trans null
    · simpa only [BitVec.add_assoc] using zeros

set_option maxRecDepth 65536 in
/-- The function moves the entries to a new block. -/
private theorem grow_moved (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : GrowSite p H c a cap n xs r m)
    (first : Since H [] [(r 4 - 4200#64, 4200)] 0 m heap) (saved : GrowSaved p fs r m heap k)
    (room : ∃ k, H.room m (k + units (grownSize xs (n + 1)))) (regs : GrowRegs c r u)
    (u3 : u 3 = BitVec.ofNat 64 (n + 1)) (u6 : u 6 = BitVec.ofNat 64 (2 ^ 60 - 1 - xs.length))
    (u1 : u 1 = BitVec.ofNat 64 xs.length) (u14 : u 14 = BitVec.ofNat 64 (8 * xs.length))
    (u15 : u 15 = a) :
    Leads p lib ⟨coreAMD64ChainGrowBase + 105#64, u, g, heap, fs⟩
      (GrowDone p H c a cap n xs r f m fs) := by
  have ⟨link, top, stack, stackTaken, vector, one, two, small⟩ := id site
  unfold grownSize largeLimit at small
  have ⟨u4, u5, df⟩ := id regs
  have ⟨code, _⟩ := id saved
  have code' := code .chainGrow
  have value {k : Nat} (less : k < 2 ^ 60) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  x_run code' 114 430
  rw [value (by omega), value (by omega), ite_eq_right (by omega)]
  have sum : BitVec.ofNat 64 (n + 1) + BitVec.ofNat 64 xs.length =
      BitVec.ofNat 64 (xs.length + (n + 1)) := by rw [← BitVec.ofNat_add, Nat.add_comm]
  x_run code' 132 344
  rw [value (by omega), value (by omega), sum]
  refine leads_pause (known := fun e => Changes [(r 4 - 80#64, 8)] heap e ∧
    readLE e (r 4 - 80#64) 8 = BitVec.ofNat 64 (xs.length + (n + 1))) ⟨by region, by x_fact⟩ ?_
  clear code code'
  rintro e ⟨stores, slot⟩
  have wide : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have still : Frozen (user p) heap e := changes_frozen (p := user p) stores
    (by simpa using by region)
  have before : Since H [] [(r 4 - 4200#64, 4200)] 0 heap e :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
      (List.forall_mem_singleton.mpr (first.owned (taken_part stackTaken wide)))
  replace first := first.trans before (by simp)
    (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, .refl⟩))
  replace saved : GrowSaved p fs r m e (BitVec.ofNat 64 (xs.length + (n + 1))) := by
    obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg, _⟩ := saved
    have guard := fixed_copy (p := user p) still host.guardFixed
    exact ⟨code.frozen still, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, slot⟩
  have code' := saved.1 .chainGrow
  refine leads_branch (fun more => ?_) fun less => ?_
  · x_run code' 155
    rw [value (by omega), ite_eq_left (by omega), entries_eight]
    exact grow_new host cover site first saved room ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      (by x_fact) (Eq.trans (by x_fact : _ = BitVec.ofNat 64 (8 * (xs.length + (n + 1))))
        (by rw [grownSize, Nat.max_eq_right (by omega)])) (by x_fact)
  · x_run code' 155 442
    rw [← BitVec.ofNat_add, value (by omega), value (by omega), ite_eq_left (by omega)]
    x_run code' 155
    rw [value (by omega), ite_eq_right (by omega), entries_eight]
    exact grow_new host cover site first saved room ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      (by x_fact) (Eq.trans (by x_fact : _ = BitVec.ofNat 64 (8 * (xs.length + xs.length)))
        (by rw [grownSize, Nat.max_eq_left (by omega)])) (by x_fact)

set_option maxRecDepth 65536 in
/-- `_M_default_append` adds RSI null pointers to the vector at RDI. -/
theorem leads_chainGrow (host : Host p lib fs) (code : Linked p CoreActiveAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4200))
    (top : Shown (reads p) 8 (r 4, 8)) (stackTaken : H.Owned m (r 4 - 4200#64) 4208)
    (vector : EntryVector (user p) H c a cap xs m) (one : Apart (r 4 - 4200#64, 4208) (c, 24))
    (two : Apart (r 4 - 4200#64, 4208) (a, 8 * cap)) (some : 0 < n)
    (small : grownSize xs n ≤ largeLimit) (room : ∃ k, H.room m (k + units (grownSize xs n)))
    (r7 : r 7 = c) (r6 : r 6 = BitVec.ofNat 64 n) :
    Leads p lib ⟨coreAMD64ChainGrowBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64ChainGrowBase, r, f, m, fs⟩ ((a, 8 * cap) :: growParts c r) fun _ fin =>
        ChainGrown (user p) H c a cap xs n (growParts c r) m fin) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr some
  have site : GrowSite p H c a cap n xs r m :=
    ⟨link, top, stack, stackTaken, vector, one, two, small⟩
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨_, _, first, last, edge, fit, limit, own, live, gap, items⟩ := vector
  have object : Owned (reads p) (writes p) 8 (c, 24) := vector.object
  unfold grownSize at small
  unfold largeLimit at small limit
  have code' := code .chainGrow
  x_run code' 43
  have none : BitVec.ofNat 64 (n + 1) ≠ 0#64 := fun is =>
    absurd ((entries_zero (by omega)).mp is) (Nat.succ_ne_zero n)
  rw [ite_eq_right none]
  refine leads_pause (known := fun e => Changes [(r 4 - 88#64, 88)] m e ∧
    GrowSaved p fs r m e (readLE m (r 4 - 80#64) 8))
    ⟨by region, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact⟩ ?_
  clear code code'
  rintro mid ⟨stores, saved⟩
  have wide : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have part : Part (r 4 - 88#64, 88) (r 4 - 4200#64, 4200) := by region
  have step : Since H [] [(r 4 - 4200#64, 4200)] 0 m mid :=
    .changes (stores.parts (List.forall_mem_singleton.mpr ⟨_, .head _, part⟩))
      (List.forall_mem_singleton.mpr (taken_part stackTaken wide))
  have ⟨code, _⟩ := id saved
  have code' := code .chainGrow
  x_run code' 105 288
  have size : BitVec.sshiftRight (a + BitVec.ofNat 64 (8 * xs.length) - a) 3 =
      BitVec.ofNat 64 xs.length := by
    have := entries_between (a := a) (Nat.zero_le xs.length) (by omega)
    rwa [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at this
  rw [entries_between fit (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), size]
  refine leads_branch (fun space => ?_) fun full => ?_
  · exact grow_there host site step saved (by omega) ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      (by x_fact)
  · refine grow_moved host cover site step saved room ⟨by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      ?_ (by x_fact) ?_ (by x_fact)
    · refine Eq.trans (by x_fact : _ = 1152921504606846975#64 - BitVec.ofNat 64 xs.length) ?_
      rw [show 1152921504606846975#64 = BitVec.ofNat 64 (2 ^ 60 - 1 - xs.length + xs.length) by
        rw [Nat.sub_add_cancel (by omega)]; rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
    · exact Eq.trans (by x_fact : _ = a + BitVec.ofNat 64 (8 * xs.length) - a)
        (add_sub_cancel_word _ _)

end BtcLean.Impl.ISA.X86.Chain
