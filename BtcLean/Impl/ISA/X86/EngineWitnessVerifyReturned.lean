import BtcLean.Impl.ISA.X86.EngineWitnessVerifyString

/-!
  # Resuming x86-64 abstractVerify with the error string

  Checked claims:
  * The service returns the expected heap pointer and length 21
    at the caller's +93 link for every allowed scratch state.
  * The string is disjoint from both active caller frames.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (prior Before)

variable {a b u : State}

/-- The link slot, argument spill space and local error occupy
the 72-byte area above the reserved lower stack. -/
theorem verifyLocal {x : Word} {n : Nat} (clear : DisjointRead 0x7000 verifySpan x n) :
    DisjointRead verifySlot 72 x n :=
  clear.storeField (shaScratch verifySlot) 72 (by decide)

/-- This explicit service accepts the actual call and supplies
the exact concatenation through the AMD64 Go interface. -/
def StringReturned (scratch : Memory) (u a b : State) : Prop :=
  VerifyConcat u a ∧ stringReply scratch a = some b ∧
  UserSpan permissions.writable 0x7000 verifySpan ∧ UserSpan permissions.readable (a.regs 4) 8 ∧
  UserSpan permissions.writable (window 6) 21 ∧
  b.pc = btcdAMD64AbstractVerifyBase + 93 ∧ b.regs 4 = equalFrame + 336 ∧
  b.regs 5 = equalFrame + 400 ∧ b.regs 14 = 0x6000 ∧ b.fsBase = u.fsBase ∧
  b.regs 46 = 0 ∧ b.regs 47 = 0 ∧ b.regs 0 = window 6 ∧ b.regs 3 = 21 ∧
  MadeString (prior 6) (fun x => x.toNat < 2 ^ 47 ∧ permissions.readable x)
    a.mem b.mem (verifyParts a) (window 6) 21 ∧
  stringBytes b.mem (window 6) 21 = VerifyMessage.bytes ∧ VerifyWrites u.mem b.mem

/-- In addition to the argument spills and arbitrary scratch, the
only data written by this service is the actual 21-byte result. -/
theorem VerifyConcat.reply (call : VerifyConcat u a) (scratch : Memory) :
    ∃ b, StringReturned scratch u a b := by
  obtain ⟨_, pc, top, bp, g, fs, l, r, nil, _, len, _, width, mem, link, _⟩ := id call
  have lower : Before (prior 6) 6 := fun _ h => h
  have dest := EngineWitness.allocate (n := 21) lower (by decide) (by decide)
  obtain ⟨made, data⟩ := call.made scratch
  let out := resume a (window 6) (stringEffect a scratch)
  let b := {out with regs := fun j => if j = 3 then a.regs 1 + a.regs 6 else out.regs j}
  have reply : stringReply scratch a = some b :=
    ite_eq_left ⟨pc, link, nil, len, width⟩
  refine ⟨b, call, reply, writable (by decide) (by decide),
    by rw [top]; exact readable (by decide), dest.2.1, link, ?_, bp, g, fs, l, r,
    rfl, ?_, ?_⟩
  · change a.regs 4 + 8 = _
    rw [top]
    rfl
  · change a.regs 1 + a.regs 6 = _
    rw [len, width]
    rfl
  dsimp only [b, out, resume]
  refine ⟨made, data, ?_⟩
  intro x n gap _ dst
  have clear : DisjointRead verifySlot 8 x n := (verifyLocal gap).storeField 0 8 (by decide)
  have fit : messageSize (verifyParts a) = 21 := made.2.1.symm
  rw [← fit] at dst
  exact (stringEffect_frame _ scratch top _ _ gap).trans
    ((VerifyMessage.framed _ _ _ _ _ dst).trans (by rw [mem]; exact clear.read_store ..))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
