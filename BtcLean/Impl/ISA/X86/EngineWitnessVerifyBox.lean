import BtcLean.Impl.ISA.X86.EngineWitnessVerifyReturned
import BtcLean.Impl.ISA.X86.ExecuteVerifyError

/-!
  # Building the x86-64 EQUALVERIFY error

  Checked claims:
  * The reached helper receives the computed 21-byte failure message.
  * The linked caller stores the real Go error and calls convT with
    the pinned type pointer and the +133 return address.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


variable {u a b c : State} {scratch : Memory}

/-- The error and nested conversion link occupy only the verification
helper's permitted 72 bytes. -/
theorem verifyError_framed (m : Memory) :
    Framed m (verifyError m verifySlot (window 6) 21) verifySlot 72 := by
  unfold verifyError
  intro x k clear
  have low : DisjointRead verifySlot 8 x k := clear.storeField 0 8 (by decide)
  erw [low.read_store, (clear.storeField 64 8 (by decide)).read_store,
    (clear.storeField 56 8 (by decide)).read_store, (clear.storeField 48 8 (by decide)).read_store]

/-- The three actual words contain code 21, the string pointer
and the returned length. -/
theorem verifyError_read (m : Memory) :
    ErrorAt (verifyError m verifySlot (window 6) 21) (verifySlot + 48) 21 (window 6) 21 := by
  change readLE _ (verifySlot + 48) 8 = _ ∧ readLE _ (verifySlot + 56) 8 = _ ∧
    readLE _ (verifySlot + 64) 8 = _
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [verifyError, DisjointRead.read_store, readLE_store64, and_self]

/-- The conversion consumes the exact local 24-byte object, with
the caller's return slot and both descriptor words readable. -/
def VerifyBox (b c : State) : Prop :=
  CheckedTrace permissions b c ∧ c.pc = btcdAMD64ConvTBase ∧
  c.regs 4 = verifySlot ∧ c.regs 5 = equalFrame + 400 ∧ c.regs 14 = 0x6000 ∧
  c.fsBase = b.fsBase ∧ c.regs 46 = 0 ∧ c.regs 47 = 0 ∧
  c.regs 0 = errorType btcdAMD64ErrorITab ∧ c.regs 3 = verifySlot + 48 ∧
  c.mem = verifyError b.mem verifySlot (window 6) 21 ∧
  readLE c.mem (c.regs 4) 8 = btcdAMD64AbstractVerifyBase + 133 ∧
  UserSpan permissions.readable (c.regs 4) 8 ∧ UserSpan permissions.readable (c.regs 3) 24 ∧
  UserSpan permissions.readable (c.regs 0) 8 ∧
  ErrorAt c.mem (c.regs 3) 21 (window 6) 21 ∧ VerifyFields c.mem ∧
  Loaded live old c.mem btcdAMD64ConvTBase btcdAMD64ConvT
    (UserSpan permissions.executable btcdAMD64ConvTBase btcdAMD64ConvT.size)

/-- All string scratch choices reach the linked conversion with
the saved verification error number and the returned message. -/
theorem StringReturned.box (reply : StringReturned scratch u a b)
    (saved : VerifySaved u.mem) (fields : VerifyFields u.mem) (code : EqualCode u.mem)
    (drop : DropImages permissions live old u.mem) : ∃ c, VerifyBox b c := by
  obtain ⟨_, _, _, _, _, pc, top, bp, g, _, lo, hi, ptr, len, _, _, keep⟩ := reply
  have write : UserSpan permissions.writable verifySlot 72 := writable (by decide) (by decide)
  have image := code.verify.after keep.kept
  have run := verifyBox (f := b.flags) (fs := b.fsBase) image.1 image.2.1
    (missesText write image.2.1) write (readable (by decide))
    (keep.saved saved).2.2.2.1 top
  rw [← pc] at run
  obtain ⟨_, c, via, addr, rsp, base, thread, seg, l, h, typ, localPtr, mem⟩ := run
  rw [ptr, len] at mem
  have move : VerifyWrites b.mem c.mem := by
    intro x n away _ _
    rw [mem]
    exact verifyError_framed _ _ _ (verifyLocal away)
  have held := (keep.trans move).kept
  refine ⟨c, via, addr, rsp, base.trans bp, thread.trans g, seg, l.trans lo, h.trans hi,
    typ, localPtr, mem, ?_, ?_, ?_, ?_, ?_, fields.after held, drop.convert.after held⟩
  · rw [rsp, mem]
    exact readLE_store64 ..
  · rw [rsp]
    exact readable (by decide)
  · rw [localPtr]
    exact readable (by decide)
  · rw [typ]
    exact readable (by decide +kernel)
  rw [localPtr, mem]
  exact verifyError_read _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
