import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyScratch

/-!
  # The RV64 EQUALVERIFY failure string

  Checked claims:
  * The deterministic concatenation service copies the two input
    strings into a separate window, preserving earlier windows.
  * The reached request produces the linked 21-byte message.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {scratch : Memory}

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


variable {y : State}


/-- The two input strings as supplied by the linked caller. -/
def verifyParts (a : State) : List (Word × Word) :=
  [(a.regs 11, a.regs 12), (a.regs 13, a.regs 14)]

/-- With a nil temporary buffer, allocate the string in the last
window and return the sum of the supplied lengths. -/
def stringReply (a : State) : Option State :=
  if a.pc = btcdRV64ConcatString2Base ∧ a.regs 1 = btcdRV64AbstractVerifyBase + 106 ∧
      a.regs 10 = 0 ∧ a.regs 12 = 14 ∧ a.regs 14 = 7 then
    let b := resume a (window 6) (VerifyMessage.write a.mem (window 6) (verifyParts a))
    some {b with regs := fun j => if j = 11 then a.regs 12 + a.regs 14 else b.regs j}
  else none

/-- The reached concatenation service preserves the caller, produces
the exact message and confines all writes to its fresh allocation. -/
def StringData (u a b : State) : Prop :=
  VerifyConcat u a ∧ stringReply a = some b ∧ Next.Resumes (prior 6) a b ∧
  b.pc = btcdRV64AbstractVerifyBase + 106 ∧ b.regs 2 = checkSP ∧ b.regs 27 = 0x6000 ∧
  b.regs 10 = window 6 ∧ b.regs 11 = 21 ∧
  MadeString (prior 6) permissions.readable a.mem b.mem (verifyParts a) (window 6) 21 ∧
  stringBytes b.mem (window 6) 21 = VerifyMessage.bytes ∧ Framed u.mem b.mem (window 6) 21

/-- The actual mismatch call admits the deterministic reply with
the two mapped strings as its sole source of bytes. -/
theorem VerifyConcat.data (call : VerifyConcat u a) : ∃ b, StringData u a b := by
  obtain ⟨_, pc, link, top, thread, mem, tmp, _, len, _, width, _, _, _, _, bytes⟩ := id call
  have size : (21 : Word).toNat = messageSize (verifyParts a) := by
    unfold verifyParts
    rw [len, width]
    rfl
  have alloc := Before.allocate (keep := prior 6) (i := 6) (n := 21)
    (fun _ h => h) (by decide) (by decide)
  have made := VerifyMessage.made (m := a.mem) alloc.1 size
  have frame := VerifyMessage.framed a.mem (window 6) (verifyParts a)
  rw [← size] at frame
  have stay : Keeps (prior 6) a.mem (VerifyMessage.write a.mem (window 6) (verifyParts a)) := by
    intro x hx
    have gap := alloc.apart (priorSpan (i := 6) (a := x) (n := 1) hx)
    simpa only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      frame.byte gap (i := 0) (by decide)
  have exactBytes := made.2.2.trans bytes
  unfold StringData stringReply
  rw [ite_eq_left ⟨pc, link, tmp, len, width⟩]
  exact ⟨_, call, rfl, ⟨rfl, rfl, rfl, stay⟩, link, top, thread, rfl,
    show a.regs 12 + a.regs 14 = 21 by rw [len, width]; rfl, made, exactBytes,
    mem ▸ frame⟩

/-- The string response includes the two spilled input pointers.
All private stack bytes can vary independently. -/
def StringReturned (scratch : Memory) (u a b : State) : Prop :=
  ∃ z, StringData u a z ∧ SpillReply scratch z b 16 32 (a.regs 11) (a.regs 13)

/-- Both string pointer arguments occupy their caller slots after
the service responds, for every permitted scratch memory. -/
theorem VerifyConcat.reply (call : VerifyConcat u a) (scratch : Memory) :
    ∃ b, StringReturned scratch u a b := by
  obtain ⟨z, data⟩ := call.data
  exact ⟨_, z, data, serviceReturn_spills scratch z 16 32 (a.regs 11) (a.regs 13)
    (by apply separate <;> decide) (by apply separate <;> decide)
    (by apply separate <;> decide) (by decide) (by decide)⟩

/-- Readable fields outside the scratch, spills and result allocation
survive the full response. -/
theorem StringReturned.read (reply : StringReturned scratch u a b)
    (lower : DisjointRead 0x7000 verifyScratch x n)
    (slots : DisjointRead serviceSlots 32 x n)
    (msg : DisjointRead (window 6) 21 x n) : readLE b.mem x n = readLE u.mem x n := by
  obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, frame⟩, spill⟩ := reply
  exact (spill.read lower slots).trans (frame _ _ msg)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
