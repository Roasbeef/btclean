import BtcLean.Impl.ISA.X86.EngineWitnessVerifyReject

/-!
  # The x86-64 EQUALVERIFY interface returned to dispatch

  Checked claims:
  * A matching key returns nil without either service.
  * A mismatch returns the actual boxed error, after independently
    chosen string and conversion scratch effects.
  * Neither path writes to the saved caller or the original input.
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


variable {u s t y : State} {left right : Memory}

/-- Only a mismatch invokes the two extra services. The result
is tied to the received public key and selected hash. -/
def VerifyResult (left right : Memory) (h : List UInt8) (key : Script.Token) (u y : State) :
    Prop :=
  (Hash160.hash160 key.data = h ∧ VerifyExit u y 0 0) ∨
  (Hash160.hash160 key.data ≠ h ∧ VerifyMismatch left right u y)

/-- The reached calls and both checked epilogues return to the
dispatcher for every choice of the two private stacks. -/
theorem TestedEqual.resume (test : TestedEqual m sig h signature key s t v u)
    (branch : EqualBranch h key u) (code : EqualCode m) (fields : VerifyFields m)
    (drop : DropImages permissions live old m) (left right : Memory) :
    ∃ y, VerifyResult left right h key u y := by
  rcases branch with ⟨hit, y, done⟩ | ⟨miss, a, call⟩
  · exact ⟨y, .inl ⟨hit, done⟩⟩
  have image := code.after test.kept
  obtain ⟨b, reply⟩ := call.reply left
  obtain ⟨c, box⟩ := reply.box test.saved (fields.after test.kept) image
    ⟨drop.method.after test.kept, drop.convert.after test.kept, drop.table.after test.kept⟩
  obtain ⟨back, copy⟩ := box.reply right
  obtain ⟨y, done⟩ := copy.reject reply test.saved image
  exact ⟨y, .inr ⟨miss, done⟩⟩

/-- The private stack, copied error and message are the only
regions that can change between the decision and dispatch. -/
theorem VerifyResult.writes (done : VerifyResult left right h key u y) :
    VerifyWrites u.mem y.mem := by
  rcases done with ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ | ⟨_, _, _, _, writes⟩
  · rw [mem]
    exact fun _ _ _ _ _ => rfl
  exact writes

/-- Dispatch regains its stack and Go thread with either the
nil pair or the linked interface table and copied object. -/
theorem VerifyResult.returned (done : VerifyResult left right h key u y) :
    y.pc = btcdAMD64DispatchOpcodeBase + 1541 ∧ y.regs 4 = equalFrame + 472 ∧
    y.regs 5 = child old + 32 ∧ y.regs 14 = 0x6000 ∧ y.fsBase = u.fsBase ∧
    y.regs 46 = 0 ∧ y.regs 47 = 0 ∧
    if Hash160.hash160 key.data = h then y.regs 0 = 0 ∧ y.regs 3 = 0
    else y.regs 0 = btcdAMD64ErrorITabBase ∧ y.regs 3 = window 5 ∧
      ErrorAt y.mem (y.regs 3) 21 (window 6) 21 ∧
      stringBytes y.mem (window 6) 21 = VerifyMessage.bytes := by
  rcases done with ⟨hit, _, pc, top, bp, g, fs, lo, hi, _, nil⟩ |
    ⟨miss, ⟨a, b, c, back, reply, copy, run⟩, err, bytes, _⟩
  · rw [ite_eq_left hit]
    exact ⟨pc, top, bp, g, fs, lo, hi, nil⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, first, _⟩ := reply
  obtain ⟨_, _, _, _, _, _, _, _, second, _⟩ := copy
  obtain ⟨_, pc, top, bp, g, fs, lo, hi, _, tag, obj⟩ := run
  rw [ite_eq_right miss]
  exact ⟨pc, top, bp, g, fs.trans (second.trans first), lo, hi, tag, obj, obj.symm ▸ err, bytes⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
