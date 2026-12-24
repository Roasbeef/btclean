import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerTransfer

/-!
  # The key array and caller after RV64 memcpy

  The live key array ends before the first saved guard. Keeping the
  copy contract separate from the instruction trace makes that write
  and the return to the checker explicit.

  Checked claims:
  * Every admitted key reaches the copy with the original vector as source.
  * The full array is readable after the scoped reply, and neither the
    saved frame nor the source vectors change.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifySequencePool (move)

/-- The local key array fits below every word saved by the checker. -/
theorem CheckerSaved.afterKey (old : CheckerSaved r m)
    (frame : Framed m heap checkedKey n) (bound : n ≤ 65) : CheckerSaved r heap := by
  have block : Framed m heap checkedKey 65 :=
    fun _ _ gap => frame _ _ (gap.storeField 0 n (by omega))
  unfold Framed at block
  simpa (disch := exact away (by decide)) only [CheckerSaved, block] using old

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker has called the linked copy and received the complete
key at the exact address used by its next load. -/
structure CopiedKey (hash signature key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (s t : State) : Prop where
  /-- The checker reaches the linked stub before the concrete response. -/
  path : ∃ u, CheckedTrace permissions s u ∧ u.pc = coreRV64MemcpyPLTBase ∧
    KeyTransfer address key.length u t
  /-- The first instruction after the copy reads the tag. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 162
  /-- The original checker arguments survive both transfers. -/
  held : CheckerHeld s.regs t.regs
  /-- The frame still contains the checker spill values and guard. -/
  saved : CheckerSaved s.regs t.mem
  /-- All writes stay inside the checker frame. -/
  frame : Framed s.mem t.mem deleteFrame 224
  /-- The two input vectors and the script code remain accessible. -/
  inputs : CodeMemory hash signature key ptr address array r t.mem
  /-- Every byte of the checked key matches the original vector. -/
  bytes : Core.ScriptRange t.mem checkedKey (checkedKey + word key.length) key

/-- The checked key copy retains all inputs protected by its caller. -/
theorem CheckerReady.copyKey {bits : Word}
    (h : CheckerReady hash signature key ptr address array r w bits)
    (size : hash.length = 20) (good : Spend.HasKeyShape key) :
    ∃ out, CopiedKey hash signature key ptr address array r w out := by
  have len := keyCopyLength good
  have bound : key.length ≤ 65 := by omega
  obtain ⟨tag, rest, rfl⟩ : ∃ tag rest, key = tag :: rest := by
    cases key with
    | nil => simp at len
    | cons tag rest => exact ⟨tag, rest, rfl⟩
  obtain ⟨a, start, pc, liveAt, args, saved, frame, inputs⟩ := h.inspect size (by omega)
  obtain ⟨src, count, obj, sig, code, ver⟩ := args good
  rw [ite_eq_left (show (tag :: rest).length = Spend.keySize tag from good)] at pc
  obtain ⟨u, path, entry, link, dst, lo, n, hold, same⟩ :=
    checkerCopyCall (start.mapped h.mapped h.access.2) h.access liveAt src count obj sig code ver
  rw [← pc] at path
  obtain ⟨call, stub, atCopy, mem, keptRegs⟩ := (inputs.image.trace path).memcpy size u.regs
  rw [← entry] at stub
  have ra := (keptRegs 1 (by decide) (by decide)).trans link
  have top := (keptRegs 2 (by decide) (by decide)).trans hold.1.1
  have dest := (keptRegs 10 (by decide) (by decide)).trans dst
  have addr := (keptRegs 11 (by decide) (by decide)).trans lo
  have bytes := (keptRegs 12 (by decide) (by decide)).trans n
  have copy := movePrefix call bytes (by omega)
  rw [dest, addr, mem] at copy
  have input := inputs.keyInput (by simp) (by omega)
  have startAddr : checkedKey.toNat = 29904 := rfl
  have transfer : KeyTransfer address (tag :: rest).length u (move call) :=
    ⟨call, stub, atCopy, ra, top, by decide, dest, addr, bytes, len, input.read,
      VerifySequenceFixture.writable (by omega) (by omega),
      input.apart _ _ (kept (by omega)), keyCopyReply atCopy ra top dest bytes len, rfl, copy⟩
  rw [same] at copy
  have writes : Framed a.mem (move call).mem deleteFrame 224 :=
    fun _ _ gap => copy.1 _ _ (gap.storeField 64 _ (by omega))
  refine ⟨move call, ⟨u, start.trans path, entry, transfer⟩, ra, hold.stub keptRegs,
    saved.afterKey copy.1 bound, ?_, inputs.after (checkerInside writes) size, ?_⟩
  · intro p k dis
    exact (writes _ _ dis).trans (frame p k dis)
  refine ⟨?_, input.source.bound, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  intro i hi
  rw [copy.2 i hi, input.source.contents i hi]

/-- The tag and size test, linked copy call and concrete response
install the original key, including its tag, in the local array. -/
theorem AtChecker.copyKey (h : AtChecker hash signature key ptr address array s t w)
    (size : hash.length = 20) (good : Spend.HasKeyShape key) :
    ∃ out, CopiedKey hash signature key ptr address array t.regs w out := by
  exact h.ready.copyKey size good

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
