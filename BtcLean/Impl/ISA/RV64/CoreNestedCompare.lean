import BtcLean.Impl.ISA.RV64.CoreNestedCompareCode
import BtcLean.Impl.ISA.RV64.CoreNestedPush
import BtcLean.Impl.ISA.RV64.CoreNestedRunCode
import BtcLean.Impl.ISA.X86.NestedRules

/-!
  # The unlocking script and the push of the redeem script on RV64

  VerifyScript compares the unlocking script with the push that it has built
  from the redeem script.

  Checked claims:
  * The program counter shows whether the unlocking script is this push.
  * The copy of the redeem script is released.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (push_short)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' dst new cp d back size ptr : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k l version cap cap' c : Nat} {rows rows' : List StackRow}
  {code program : List UInt8} {u : State} {post : State → Prop}
  {vals : List (Word × Nat × Word)}

/-- The variables after the comparison. -/
abbrev matchedCells (size ptr : Word) : List (Word × Nat × Word) :=
  [(212#64, 4, size), (184#64, 8, ptr)]

/-- The vector with the copy of the redeem script is released. -/
private theorem dropVector (fixed : VerifyFixed p H lib S base start R)
    (linked : CoreWitness.Linked p base) (above : Above vals)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows'
      ((cp, l) :: temp))
    (pc : u.pc = CoreWitness.releaseEntry) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (top : u.regs 2 = R.sp) (obj : u.regs 10 = R.sp + 128#64) (small : l < 2 ^ 64)
    (first : (128#64, 8, cp) ∈ vals) (last : (144#64, 8, cp + word l) ∈ vals) (some : cp ≠ 0)
    (next : ∀ v heap, CallSite R.sp u.regs back v →
      Changes (spots R.sp [(18446744073709551584#64, 32)]) u.mem heap →
      H.Keeps ([(cp, l)] ++ spots R.sp scratchSlots) heap v.mem →
      VerifyStage H S base start R mine k heap vals out cap rows out' cap' rows'
        ((cp, l) :: temp) →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have full : R.sp = R.sp + 18446744073709551584#64 + 32#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  obtain ⟨room, seen⟩ := h.leafReady (inner := R.sp + 18446744073709551584#64) (low := 0)
    (taken := 32) fixed full (by decide) (by decide)
  have c0 := h.cells _ first
  have c1 := h.cells _ last
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc, ra, sp, a0, a1, kept, keep⟩ := CoreWitness.releaseVector
    (vec := R.sp + 128#64) (data := cp) (stop := cp + word l) (linked.work fixed.ses h.work) room
    (top.trans full) obj seen
    (fixed.ses.readable h.work (r := (R.sp + 128#64, 24)) ⟨S, List.mem_cons_self,
      fixed.slot 128#64 24 (by decide)⟩)
    ((fixed.frame.room fixed.ses).even 128#64 8 (by decide))
    (show SlotsApart (18446744073709551584#64, 32) (128#64, 24) by decide).spots c0 (by
      rw [BitVec.add_assoc]
      exact c1) some
  have keep' : Changes (spots R.sp [(18446744073709551584#64, 32)]) m t.mem := by
    simpa [spots] using keep
  have h1 := h.leaf fixed above keep' (List.forall_mem_singleton.mpr (.offsets (by decide)))
  rw [← full] at sp
  refine .code path (h1.destroy fixed above ⟨pc, rfl, ra.trans link, sp, kept⟩ even a0 (a1.trans (by
    rw [BitVec.add_comm, BitVec.add_sub_cancel])) small fun v site keep2 h2 =>
      next v t.mem site keep' keep2 h1 h2)

/-- The push is built and compared with the unlocking script. -/
theorem nestedMatch (fixed : VerifyFixed p H lib S base start R)
    (linked : CoreWitness.Linked p base)
    (h : Pushing p H S base start R mine (k + 1) code program dst new version out cap rows out'
      cap' rows' cp u) (short : code.length ≤ 520) (small : program.length ≤ 520)
    (next : ∀ v d c size ptr, VerifySite (R.nesting out' rows'.length cap')
        (if R.sigCode = Script.pushEncoding code then verifyEntry + 1952 else
          verifyEntry + 1834) v →
      FieldSize size (Script.pushEncoding code).length c → (c ≠ 0 → ptr = d) →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (matchedCells size ptr ++
        nestCells R dst code.length version new program.length) out cap rows out' cap' rows'
        (scriptBlocks d c ++ (new, program.length) :: heldBlocks dst code.length) →
      Served p lib post v) : Served p lib post u := by
  have some := h.some
  refine nestedPushed fixed h short small fun v d c site vec result script bytes h => ?_
  have few := push_short code
  obtain ⟨names, trail, -⟩ := h.trail
  have sig := fixed.sig.now trail
  have dataRead : Span p.readable d (Script.pushEncoding code).length := by
    rcases script.form with ⟨inline, rfl, -, -⟩ | ⟨large, block⟩
    · exact fixed.ses.readable h.work (r := (R.sp + 184#64, (Script.pushEncoding code).length))
        ⟨S, List.mem_cons_self, (Part.head (by omega)).trans (fixed.slot 184#64 28 (by decide))⟩
    · refine fixed.ses.readable h.work (r := (d, (Script.pushEncoding code).length))
        ⟨(d, c), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ ?_)))), .head block.fits⟩
      rw [scriptBlocks_some large]
      exact List.mem_singleton_self _
  have expected : ScriptAt p v.mem (R.sp + 184#64) d (Script.pushEncoding code) :=
    { object := script.storage
      even := (fixed.frame.room fixed.ses).even 184#64 8 (by decide)
      objectRead := fixed.ses.readable h.work (r := (R.sp + 184#64, 32))
        ⟨S, List.mem_cons_self, fixed.slot 184#64 32 (by decide)⟩
      read := dataRead
      bytes := script.bytes
      small := by omega }
  have at28 : R.sp + 184#64 + 28#64 = R.sp + 212#64 := by
    rw [BitVec.add_assoc]
    rfl
  have kind : FieldSize (readLE v.mem (R.sp + 212#64) 4) (Script.pushEncoding code).length c := by
    rcases script.form with ⟨inline, -, none, size⟩ | ⟨large, block⟩
    · rw [at28] at size
      exact .inl ⟨size, inline, none⟩
    · have size := block.size
      rw [at28] at size
      exact .inr ⟨size, by omega⟩
  have far : c ≠ 0 → readLE v.mem (R.sp + 184#64) 8 = d := by
    intro some
    rcases script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  generalize readLE v.mem (R.sp + 212#64) 4 = size at h kind
  generalize readLE v.mem (R.sp + 184#64) 8 = ptr at h far
  obtain ⟨pcU, r, m⟩ := v
  obtain rfl : pcU = verifyEntry + 1772 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, link, regs, arg, same⟩ := comparePush (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold vec result sig expected
  rw [← same] at h bytes
  refine .code path (dropVector fixed linked builtAbove (h.permTemp List.perm_middle) pc link
    (by split <;> decide) (nestedRegs regs).1 arg (by omega) (by simp) (by simp) some
    fun w heap back keep1 keep2 h1 h2 => ?_)
  have own : (new, program.length) ∈ scriptBlocks d c ++ (new, program.length) ::
      heldBlocks dst code.length := List.mem_append_right _ List.mem_cons_self
  refine next w d c size ptr ⟨back.pc, backRegs regs back nestedOwn⟩ kind far ?_
    (h2.forget fun v mem => ?_)
  · refine (h1.bytes (rs := [(cp, code.length)]) (os := scratchSlots) fixed
      (.inr (List.mem_cons_of_mem _ own)) (by omega) keep2 (List.forall_mem_singleton.mpr
        (h1.firstApart own)) (by decide) (by decide)).trans ?_
    exact (h.bytesStored fixed (.inr (by simp)) (by omega) keep1 (by decide)
      (by decide)).trans bytes
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto

end BtcLean.Impl.ISA.RV64.CoreScriptHash
