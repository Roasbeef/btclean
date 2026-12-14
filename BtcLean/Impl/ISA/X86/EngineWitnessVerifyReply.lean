import BtcLean.Impl.ISA.X86.EngineWitnessVerifyCopy

/-!
  # Converting the x86-64 verification error

  Checked claims:
  * The reached conversion returns a readback of the local error.
  * It preserves the message, protected inputs and the caller's saved
    words for every choice of private stack contents.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (prior Before copyError)

variable {u a b c back : State} {scratch lower : Memory}

/-- The service returns via the actual link after copying the three
source fields. Neither the boxed error nor the spilled arguments
overlap the string allocation. -/
def ErrorReply (scratch : Memory) (b c back : State) : Prop :=
  VerifyBox b c ∧ boxReply scratch c = some back ∧
  UserSpan permissions.writable 0x7000 verifySpan ∧ UserSpan permissions.writable (window 5) 24 ∧
  back.pc = btcdAMD64AbstractVerifyBase + 133 ∧ back.regs 4 = equalFrame + 336 ∧
  back.regs 5 = equalFrame + 400 ∧ back.regs 14 = 0x6000 ∧ back.fsBase = b.fsBase ∧
  back.regs 46 = 0 ∧ back.regs 47 = 0 ∧ back.regs 0 = window 5 ∧
  readLE back.mem verifySlot 8 = btcdAMD64AbstractVerifyBase + 133 ∧
  Copies (prior 5) (fun x => x.toNat < 2 ^ 47 ∧ permissions.readable x)
    c.mem back.mem (c.regs 4) (c.regs 3) (window 5) ∧
  ErrorAt back.mem (window 5) 21 (window 6) 21 ∧
  stringBytes back.mem (window 6) 21 = stringBytes b.mem (window 6) 21 ∧
  VerifyWrites b.mem back.mem

/-- For the reached conversion the existing responder selects the old
conversion window. The ABI wrapper then accounts for the two spills
and arbitrary lower scratch without changing the copy or the link. -/
theorem VerifyBox.reply (box : VerifyBox b c) (scratch : Memory) :
    ∃ back, ErrorReply scratch b c back := by
  obtain ⟨_, pc, top, bp, g, fs, lo, hi, typ, _, mem, link, _, _, _, data, fields, _⟩ := id box
  have lower : Before (prior 5) 5 := fun _ h => h
  have dest := EngineWitness.allocate (n := 24) lower (by decide) (by decide)
  let heap := copyError c.mem (c.regs 3) (window 5)
  let raw := resume c (window 5) heap
  let back := {raw with mem := boxEffect c scratch heap}
  have orig : respond c = some raw := by
    simp only [respond, pc, typ, top]
    rfl
  have reply : boxReply scratch c = some back := by
    have size : readLE c.mem (c.regs 0) 8 = 24 := by rw [typ]; exact fields.2.2.2
    rw [boxReply, ite_eq_left ⟨pc, link, size⟩, orig]
    rfl
  have copied := box.data scratch
  dsimp only at copied
  refine ⟨back, box, reply, writable (by decide) (by decide), dest.2.1, link, ?_,
    bp, g, fs, lo, hi, rfl, ?_⟩
  · change c.regs 4 + 8 = _
    rw [top]
    rfl
  dsimp only [back, raw, resume]
  refine ⟨?_, copied, copied.fields data, ?_, ?_⟩
  · rw [top] at link
    exact (boxEffect_frame scratch heap top).2.trans
      ((copyVerify_framed _ _ _ _ _ (separate (by decide) (by decide) (by decide))).trans link)
  · rw [stringBytes_framed (boxEffect_frame scratch heap top).1
      (separate (by decide) (by decide) (by decide))]
    unfold heap
    have sep : DisjointRead (window 5) 24 (window 6) 21 :=
      separate (by decide) (by decide) (by decide)
    have localGap : DisjointRead verifySlot 72 (window 6) 21 :=
      separate (by decide) (by decide) (by decide)
    rw [stringBytes_framed (copyVerify_framed _ _ _) sep, mem,
      stringBytes_framed (verifyError_framed _) localGap]
  intro x k gap boxed _
  exact ((boxEffect_frame scratch heap top).1 _ _ gap).trans
    ((copyVerify_framed _ _ _ _ _ boxed).trans
      (by rw [mem]; exact verifyError_framed _ _ _ (verifyLocal gap)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
