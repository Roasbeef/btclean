import BtcLean.Impl.ISA.RV64.Chain.Tip.NewList
import BtcLean.Impl.ISA.RV64.Chain.Tip.TraceStep
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyDone

/-!
  # Core's `ConnectTip` on x86-64 gets a larger block for the list of connected blocks

  Checked claims:
  * `leads_growNew`: the program requests a block of twice the size and stores an empty record.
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
  {fits : List Word → Word → Prop} {lang fs x y d e w a s mode code : Word}
  {c k z n o : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock}
  {vs : List Word} {post : State → Prop}

/-- The registers while the program copies the records from the block at `a` to that at `s`. -/
def MoveRegs (r : Nat → Word) (w a s : Word) (o : Nat) (u : Nat → Word) : Prop :=
  u 4 = r 4 - 1480#64 ∧ u 5 = r 4 - 8#64 ∧ u 13 = w ∧ u 15 = a ∧ u 14 = s ∧
    u 12 = s + BitVec.ofNat 64 (48 * o) ∧ u 6 = a + BitVec.ofNat 64 (24 * o) ∧
      u 3 = a + BitVec.ofNat 64 (24 * o) ∧ Forward u

/-- A number of records, from the size of the records in bytes. The program divides by three with
a multiplication. -/
private theorem count_records (o : Nat) (small : 24 * o < 2 ^ 63) :
    (BitVec.ofNat 64 (24 * o)).sshiftRight 3 * 12297829382473034411#64 = BitVec.ofNat 64 o := by
  have msb : (BitVec.ofNat 64 (24 * o)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have shifted : (BitVec.ofNat 64 (24 * o)) >>> 3 = BitVec.ofNat 64 (3 * o) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  rw [BitVec.sshiftRight_eq_of_msb_false msb, shifted, Nat.mul_comm, BitVec.ofNat_mul,
    BitVec.mul_assoc, show BitVec.ofNat 64 3 * 12297829382473034411#64 = 1#64 by decide,
    BitVec.mul_one]

set_option maxRecDepth 65536 in
/-- The program requests a block of twice the size and stores an empty record in it. -/
theorem leads_growNew
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      (traceParts T.trace a o ++ applyParts r) n mid)
    (u4 : u 4 = r 4 - 1480#64) (u5 : u 5 = r 4 - 8#64) (u13 : u 13 = w) (df : Forward u)
    (u0 : u 0 = a + BitVec.ofNat 64 (24 * o))
    (traced : readLE mid (r 4 - 1456#64) 8 = T.trace)
    (edge : readLE mid (r 4 - 1424#64) 8 = a + BitVec.ofNat 64 (24 * o))
    (trace : EntryVector (user p) H T.trace a (3 * o) vs mid) (some : 0 < o)
    (wide : 48 * o ≤ largeLimit) (enough : n + units (48 * o) ≤ applyRoom c z)
    (next : ∀ q g heap s, MoveRegs r w a s o q → q 0 = a → q 2 = s →
      readLE heap (r 4 - 1456#64) 8 = T.trace → NewList (user p) H T a s o vs heap →
        ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
          ((s, 48 * o) :: (traceParts T.trace a o ++ applyParts r)) (n + units (48 * o)) heap →
            Leads p lib ⟨coreAMD64ConnectTipBase + 3800#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 3653#64, u, g, mid, fs⟩ post := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have stack := entry.ready.stack
  rw [base] at stack
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at stack
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have object := trace.object
  have header : Owned (reads p) (writes p) 8 (T.trace, 24) := object
  have first := trace.first
  have small : 24 * o < 2 ^ 63 := by
    unfold largeLimit at wide
    omega
  have bytes : a + BitVec.ofNat 64 (24 * o) - a = BitVec.ofNat 64 (24 * o) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have count := count_records o small
  have few : 48 * o ≤ 2 ^ 63 := by
    unfold largeLimit at wide
    omega
  have fewer : o < 2 ^ 58 := by
    unfold largeLimit at wide
    omega
  have other : ¬BitVec.ofNat 64 o = 384307168202282325#64 := by
    intro same
    have := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    unfold largeLimit at wide
    simp at this
    omega
  have moved : ¬a + BitVec.ofNat 64 (24 * o) = a := by
    intro same
    have := congrArg (· - a) same
    simp only [bytes, BitVec.sub_self] at this
    have := congrArg BitVec.toNat this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat] at this
    omega
  have small' : (BitVec.ofNat 64 o).toNat = o := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have carry : ¬2 ^ 64 ≤ (BitVec.ofNat 64 o).toNat + (BitVec.ofNat 64 o).toNat := by
    rw [small']
    omega
  have double : BitVec.ofNat 64 o + BitVec.ofNat 64 o = BitVec.ofNat 64 (2 * o) := by
    rw [← BitVec.ofNat_add, Nat.two_mul]
  have nonzero : ¬BitVec.ofNat 64 (2 * o) = 0#64 := by
    intro same
    have := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  x_run code'
  rw [bytes, count, ite_eq_right other]
  x_run code'
  rw [ite_eq_right moved, ite_eq_right carry]
  x_run code'
  rw [double, ite_eq_right nonzero]
  have capped : ¬384307168202282325 < (BitVec.ofNat 64 (2 * o)).toNat := by
    unfold largeLimit at wide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have product : BitVec.ofNat 64 (2 * o) * 24#64 = BitVec.ofNat 64 (48 * o) := by
    rw [show 48 * o = 2 * o * 24 by omega, BitVec.ofNat_mul (2 * o)]
  x_run code'
  rw [ite_eq_right capped, product]
  refine leads_applyPush entry state (by simp) rfl fun heap state pushed back used => ?_
  have ⟨saved, _⟩ := state.base entry.ready.later
  have ⟨_, _, keep, _, _⟩ := saved.1
  have below : Owned (reads p) (writes p) 16 (r 4 - 1488#64 - 4104#64, 4104) := by region
  have shown : Shown (reads p) 8 (r 4 - 1488#64, 8) := by region
  x_heap (leads_new (n := 48 * o) entry.cover.heaps (some := by omega) (small := wide)
    (room := state.1.left (total := applyRoom c z) entry.ready.room (by omega)))
    with q out same held grant
  obtain ⟨s, q0⟩ : ∃ s, q 0 = s := ⟨_, rfl⟩
  rw [q0, show r 4 + 18446744073709546032#64 = r 4 - 1488#64 - 4096#64 by bv_decide] at grant
  have own : Owned (reads p) (writes p) 16 (s, 48 * o) := granted_own (p := user p) grant
  have fresh := unused_grant grant
  have inside : ∀ b ∈ [(r 4 - 1488#64 - 4096#64, 4096)], Part b (applyDeep r) := fun b mem => by
    obtain rfl := List.mem_singleton.mp mem
    region
  obtain ⟨headApart, listApart⟩ : Apart (applyDeep r) (T.trace, 24) ∧
      Apart (applyDeep r) (a, 8 * (3 * o)) := by
    have ⟨⟨_, _, _, run⟩, _⟩ := id state
    exact ⟨(run.mine (b := (T.trace, 24)) (by simp)).2 _ (.head _),
      (run.mine (b := (a, 8 * (3 * o))) (by simp)).2 _ (.head _)⟩
  have far : Apart (s, 48 * o) (applyLow r) :=
    fresh.apart (state.owned (b := applyLow r) (by simp))
  have gap : Apart (s, 48 * o) (T.trace, 24) :=
    fresh.apart (state.owned (b := (T.trace, 24)) (by simp))
  have off : Apart (s, 48 * o) (a, 8 * (3 * o)) :=
    fresh.apart (state.owned (b := (a, 8 * (3 * o))) (by simp))
  have slots : Copy heap out (r 4 - 1480#64) (r 4 - 1480#64) 64 :=
    (Since.grant grant).copy (state.owned (b := applyLow r) (by simp))
      (List.forall_mem_singleton.mpr (by region))
  have clearOf (q : Word × Nat) (h : Apart (applyDeep r) q) :
      ∀ b ∈ [] ++ [(r 4 - 1488#64 - 4096#64, 4096)], Apart b q := fun b mem =>
    h.mono (inside b (by rwa [List.nil_append] at mem))
  have kept : EntryVector (user p) H T.trace a (3 * o) vs heap :=
    trace.kept used (by simp) (by simp) (state.owned (b := (T.trace, 24)) (by simp))
  have old : EntryVector (user p) H T.trace a (3 * o) vs out :=
    kept.past (.grant grant) (clearOf _ headApart) (clearOf _ listApart) (List.forall_mem_nil _)
  have copy : Copy mid out (r 4 - 1480#64) (r 4 - 1480#64) 64 := fun i lt =>
    (slots i lt).trans (pushed i lt)
  clear slots pushed used back bytes count first double other small' carry nonzero capped product
  have state := state.grant grant same inside
  have real : s ≠ 0#64 := entry.host.live
    ⟨Nat.mod_one _, (owned_front own (by omega : 1 ≤ 48 * o)).toShown.read⟩
  have cells : RV64.Span (writes p) (s + BitVec.ofNat 64 (24 * o)) 24 :=
    own.write.field (24 * o) 24 (by omega)
  have cellsRead : RV64.Span (reads p) (s + BitVec.ofNat 64 (24 * o)) 24 :=
    own.read.field (24 * o) 24 (by omega)
  have pair : RV64.Span (writes p) (s + BitVec.ofNat 64 (24 * o)) 16 :=
    own.write.field (24 * o) 16 (by omega)
  have third : RV64.Span (writes p) (s + (BitVec.ofNat 64 (24 * o) + 16#64)) 8 := by
    rw [← BitVec.add_assoc]
    exact cells.field 16 8 (by omega)
  have traced' : readLE out (r 4 - 1456#64) 8 = T.trace := by x_fact
  have edge' : readLE out (r 4 - 1424#64) 8 = a + BitVec.ofNat 64 (24 * o) := by x_fact
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have frame : q 5 = r 4 - 8#64 := by x_fact
  have end_ : q 3 = BitVec.ofNat 64 (24 * o) := by x_fact
  have top : q 4 = r 4 - 1480#64 := by x_fact
  have w13 : q 13 = w := by x_fact
  have a15 : q 15 = a := by x_fact
  have s12 : q 12 = BitVec.ofNat 64 (48 * o) := by x_fact
  x_run code' 3800
  rw [ite_eq_right moved]
  x_run code' 3800
  have part : Part (s + BitVec.ofNat 64 (24 * o), 24) (s, 48 * o) := part_slice (by omega)
  obtain ⟨E, at_E⟩ : ∃ E, s + BitVec.ofNat 64 (24 * o) = E := ⟨_, rfl⟩
  rw [show s + (BitVec.ofNat 64 (24 * o) + 16#64) = E + 16#64 by rw [← BitVec.add_assoc, at_E],
    show s + (BitVec.ofNat 64 (24 * o) + 8#64) = E + 8#64 by rw [← BitVec.add_assoc, at_E], at_E]
  rw [at_E] at part cells
  have inner (j : Nat) (fit : j + 8 ≤ 24) : Part (E + BitVec.ofNat 64 j, 8) (E, 24) :=
    part_slice fit
  have stores : Changes [(E, 24)] out (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 out (E + 16#64) 0#64) E 0#64) (E + 8#64) 0#64) := by
    have low : Part (E, 8) (E, 24) := by
      have := inner 0 (by omega)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact changes_store (changes_store (changes_store (fun _ _ => rfl) (inner 16 (by omega))
      (.head _) _) low (.head _) _) (inner 8 (by omega)) (.head _) _
  obtain ⟨fin, at_f⟩ : ∃ fin, Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 out (E + 16#64) 0#64) E 0#64) (E + 8#64) 0#64 = fin := ⟨_, rfl⟩
  rw [at_f] at stores ⊢
  have one : readLE fin E 8 = 0#64 := by
    rw [← at_f]
    x_fact
  have two : readLE fin (E + 8#64) 8 = 0#64 := by
    rw [← at_f]
    x_fact
  have three : readLE fin (E + 16#64) 8 = 0#64 := by
    rw [← at_f]
    x_fact
  clear at_f
  have used' : H.Owned out E 24 := used_part (state.owned (b := (s, 48 * o)) (by simp)) part
  have since : Since H [] [(E, 24)] 0 out fin :=
    .changes stores (List.forall_mem_singleton.mpr used')
  have away (q : Word × Nat) (h : Apart (s, 48 * o) q) :
      ∀ b ∈ [] ++ [(E, 24)], Apart b q := fun b mem => by
    obtain rfl := List.mem_singleton.mp (by rwa [List.nil_append] at mem)
    exact h.mono part
  have slots : Copy out fin (r 4 - 1480#64) (r 4 - 1480#64) 64 := changes_copy stores
    (List.forall_mem_singleton.mpr (far.mono part))
  have old' : EntryVector (user p) H T.trace a (3 * o) vs fin :=
    old.past since (away _ gap) (away _ off) (List.forall_mem_nil _)
  have live : H.block fin s (48 * o) := since.blocks _ _ (by omega) real grant.live (by simp)
  have state := state.stored stores (List.forall_mem_singleton.mpr
    ⟨cells, (s, 48 * o), by simp, part⟩)
  have off' : Apart (s, 48 * o) (a, 24 * o) := by
    rw [show 24 * o = 8 * (3 * o) by omega]
    exact off
  refine next _ _ fin s ?regs (by x_fact) (by x_fact) ?trace
    ⟨real, own, live, gap, off', old', by rwa [at_E], by rwa [at_E], by rwa [at_E]⟩ state
  case trace =>
    have := slots
    x_fact
  case regs =>
    have more : readLE out (T.trace + 16#64) 8 = a + BitVec.ofNat 64 (24 * o) :=
      old.edge.trans (by rw [show 8 * (3 * o) = 24 * o by omega])
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      (by rw [← more]; x_fact), by x_fact, by unfold Forward; x_fact⟩

end BtcLean.Impl.ISA.X86.Chain
