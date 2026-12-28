import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyCached
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyKept
import BtcLean.Impl.ISA.X86.Chain.Tip.BlankBlock

/-!
  # Core's `ConnectTip` on x86-64 makes a record for a block

  Checked claims:
  * `leads_applyNew`: if the caller gave no block, the program requests memory for one.
  * `leads_applyFill`: it writes an empty block into this memory and calls the function that reads
    the block of the entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e a : Word} {c k z : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {V : ChainView}
  {R ts : List (Word × Nat)} {post : State → Prop}

private theorem zero_halves {m : Memory} {a : Word} (one : readLE m a 4 = 0#64)
    (two : readLE m (a + 4#64) 4 = 0#64) : readLE m a 8 = 0#64 := by
  have whole : readLE m a 8 = readLE m a 4 ||| readLE m (a + 4#64) 4 <<< 32 := by
    simp only [Btcd.RiscV.readLE, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul]
    bv_decide
  rw [whole, one, two]
  rfl

private theorem zero_three {m : Memory} {a : Word} (one : readLE m a 2 = 0#64)
    (two : readLE m (a + 2#64) 1 = 0#64) : readLE m a 3 = 0#64 := by
  have whole : readLE m a 3 = readLE m a 2 ||| readLE m (a + 2#64) 1 <<< 16 := by
    simp only [Btcd.RiscV.readLE, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul]
    bv_decide
  rw [whole, one, two]
  rfl

set_option maxRecDepth 65536 in
/-- The program requests memory for a block and its reference record. -/
theorem leads_applyNew
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V (applyParts r) c mid)
    (kept : ApplyEarly K T r e u mid) (u4 : u 4 = r 4 - 1480#64) (empty : x = 0#64)
    (next : ∀ q g heap a, q 4 = r 4 - 1480#64 → q 0 = a → ApplyEarly K T r e q heap →
      Owned (reads p) (writes p) 16 (a, 128) → H.block heap a 128 → a ≠ 0#64 →
      (∀ b ∈ applyParts r, Apart (a, 128) b) →
      ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
        ⟨V.active, none, none, []⟩ V ((a, 128) :: applyParts r) (c + units 128) heap →
        Leads p lib ⟨coreAMD64ConnectTipBase + 1426#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 105#64, u, g, mid, fs⟩ post := by
  have room : applyRoom c z = units 128 + units (48 * (z + 1)) + 40 * c := rfl
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have given := entry.given
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have ⟨first, second⟩ := state.pair entry
  have ⟨frame, entry', verdict, caller, forward, one, two, three⟩ := kept
  x_run code'
  rw [ite_eq_left empty]
  x_run code'
  have state := state.store (a := r 4 + 18446744073709550176#64) (v := u 0) (by simp)
    (by region) (by region)
  obtain ⟨timed, at_t⟩ :
      ∃ x, x = Btcd.RiscV.storeLE 8 mid (r 4 + 18446744073709550176#64) (u 0) := ⟨_, rfl⟩
  rw [← at_t] at state ⊢
  have kept : ApplyEarly K T r e u timed :=
    ⟨frame, entry', verdict, caller, forward, by rw [at_t]; x_fact, by rw [at_t]; x_fact,
      by rw [at_t]; x_fact⟩
  clear one two three
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back _ => ?_
  replace kept := kept.copied (q := put (put u 7 128#64) 4 (r 4 + 18446744073709550128#64))
    (by x_keeps) (by x_fact) pushed
  clear pushed
  have ⟨saved, _⟩ := state.base entry.ready.later
  have ⟨_, _, keep, _, _⟩ := saved.1
  have size : units 128 + c ≤ applyRoom c z := by omega
  have below : Owned (reads p) (writes p) 16 (r 4 - 1488#64 - 4104#64, 4104) := by region
  have shown : Shown (reads p) 8 (r 4 - 1488#64, 8) := by region
  x_heap (leads_new (n := 128) entry.cover.heaps (some := Nat.succ_pos _)
    (small := by decide) (room := state.1.left (total := applyRoom c z) entry.ready.room
      (by omega))) with q out same held grant
  obtain ⟨a, q0⟩ : ∃ a, q 0 = a := ⟨_, rfl⟩
  rw [q0] at grant
  have own : Owned (reads p) (writes p) 16 (a, 128) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have far : ∀ b ∈ applyParts r, Apart (a, 128) b := fun b mem =>
    fresh.apart (state.owned mem)
  have slots : Copy heap out (r 4 - 1480#64) (r 4 - 1480#64) 64 :=
    (Since.grant grant).copy (state.owned (b := applyLow r) (by simp))
      (List.forall_mem_singleton.mpr (by region))
  have state := state.grant grant same (fun b mem => by
    obtain rfl := List.mem_singleton.mp mem
    region)
  have nonzero : a ≠ 0#64 := entry.host.live (by region)
  replace kept := kept.copied (q := q) (by x_keeps) (by x_fact) slots
  exact next q _ out a (by x_fact) q0 kept own grant.live nonzero far state

set_option maxRecDepth 65536 in
/-- The program fills the record of the block and calls `ReadBlockFromDisk`. -/
theorem leads_applyFill
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V ((a, 128) :: applyParts r) (c + units 128) mid)
    (kept : ApplyEarly K T r e u mid) (u4 : u 4 = r 4 - 1480#64) (u0 : u 0 = a)
    (block : Owned (reads p) (writes p) 16 (a, 128)) (live : H.block mid a 128)
    (nonzero : a ≠ 0#64) (away : ∀ b ∈ applyParts r, Apart (a, 128) b)
    (next : ∀ q g heap, q 4 = r 4 - 1488#64 → q 7 = K.manager → q 6 = a + 16#64 → q 2 = e →
      ApplyKept K T r e (a + 16#64) a q heap →
      readLE heap (r 4 - 1488#64) 8 = coreAMD64ConnectTipBase + 1702#64 →
      ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
        ⟨V.active, none, none, []⟩ V ((a, 128) :: applyParts r) (c + units 128) heap →
      H.block heap a 128 → BlankBlock p a heap →
        Leads p lib ⟨2229008#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 1426#64, u, g, mid, fs⟩ post := by
  have room : applyRoom c z = units 128 + units (48 * (z + 1)) + 40 * c := rfl
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨⟨shown, fixed⟩, value⟩ := entry.one
  have shown : Shown (reads p) 8 (12406520#64, 8) := shown
  have ⟨_, later⟩ := state.base entry.ready.later
  have keep := fixed_copy (p := user p) later fixed
  have counts : readLE mid 12406520#64 8 = 4294967297#64 := by x_fact
  have code' := (entry.act.frozen later) .connectTip
  have ⟨frame, entry', verdict, caller, forward, one, two, three⟩ := kept
  have ⟨tip, _⟩ := id state
  obtain ⟨V', R', calm, run⟩ := tip
  have mine := run.mine (b := (a, 128)) (by simp)
  have ⟨fields, manager⟩ := entry.calls.files run.run.node
  have fieldsStack : Apart (callStack 1048576 r) (K.state + 72#64, 32) :=
    entry.ready.node.chain.below.1
  have fieldsBlock : Apart (K.state + 72#64, 32) (a, 128) :=
    mine.2 _ (.tail _ (List.mem_append_left _ (.head _)))
  have low : Apart (applyLow r) (a, 128) := (away _ (by simp)).symm
  have gap : Apart (applyDeep r) (a, 128) := mine.2 _ (.head _)
  have differ : a + 52#64 ≠ a + 20#64 := fun h => by bv_decide
  have differ' : a + 84#64 ≠ a + 52#64 := fun h => by bv_decide
  x_run code'
  rw [ite_eq_right differ]
  x_run code'
  rw [ite_eq_right differ'.symm]
  x_run code'
  rw [ite_eq_right differ']
  x_run code'
  x_run code'
  refine leads_pause (known := fun fin => Changes [(a, 128), (r 4 - 1432#64, 8),
      (r 4 - 1488#64, 8)] mid fin ∧ BlankBlock p a fin ∧ readLE fin (r 4 - 1432#64) 8 = a + 16#64 ∧
        readLE fin (r 4 - 1488#64) 8 = 4304998#64)
    ⟨by region, ⟨by region, by x_fact, by x_fact, fun j lt => ?_,
      zero_three ?_ ?_⟩, by x_fact,
      by x_fact⟩ ?_
  · interval_cases j <;> refine zero_halves ?_ ?_ <;>
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd] <;>
      x_fact <;> rfl
  · x_fact
    rfl
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    x_fact
    rfl
  clear code'
  rintro heap ⟨step, blank, body, back⟩
  have used : ∀ q ∈ [(a, 128), (r 4 - 1432#64, 8), (r 4 - 1488#64, 8)], H.Owned mid q.1 q.2 := by
    have whole := run.run.node.owned _ (.head _)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨mine.1, used_part (state.owned (b := applyLow r) (by simp))
      (show Part (r 4 - 1432#64, 8) (applyLow r) by region),
      used_part whole (show Part (r 4 - 1488#64, 8) (applyDeep r) by region)⟩
  have since : Since H [] [(a, 128), (r 4 - 1432#64, 8), (r 4 - 1488#64, 8)] 0 mid heap :=
    .changes step used
  have same : Frozen (user p) mid heap := changes_frozen (p := user p) step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region⟩)
  have filled : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V ((a, 128) :: applyParts r) (c + units 128) heap := by
    refine state.aside (j := 0) since same ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inr ⟨_, .head _, .refl⟩, .inr ⟨applyLow r, by simp, by region⟩, .inl (by region)⟩
  have held : ∀ x : Word, Part (x, 8) (applyLow r) → Apart (r 4 - 1432#64, 8) (x, 8) →
      Copy mid heap x x 8 := fun x part other => changes_copy step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨low.symm.mono_right part, other,
      (show Apart (r 4 - 1488#64, 8) (applyLow r) by region).mono_right part⟩)
  have first' := held (r 4 - 1424#64) (by region) (by region)
  have second' := held (r 4 - 1456#64) (by region) (by region)
  have third := held (r 4 - 1464#64) (by region) (by region)
  refine next _ _ heap (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      body⟩ back filled
    (since.blocks _ _ (Nat.succ_pos _) nonzero live fun _ mem => nomatch mem) blank

end BtcLean.Impl.ISA.X86.Chain
