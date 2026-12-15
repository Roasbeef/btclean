import BtcLean.Impl.ISA.RV64.EngineWitnessSigningData
import BtcLean.Impl.ISA.RV64.ExecuteSigningActive

/-!
  # Entry and termination of the script replacement loop

  Checked claims:
  * The header transfers and reloads supply the actual script pointer,
    length, capacity and selected position alongside a zero cursor.
  * Equality with the original input count reaches mode selection.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {w y z : State} {len n : Nat}

/-- These registers and memory fields hold at each input test. -/
structure SigningCursor (body : TxBody) (i : Nat) (ptr : Word) (len : Nat)
    (z : State) (n : Nat) (w : State) : Prop where
  /-- The next checked instruction compares the cursor with the length. -/
  pc : w.pc = btcdRV64CalcSignatureHashBase + 242
  /-- The signing stack and thread are intact. -/
  caller : w.regs 2 = signingSP ∧ w.regs 27 = 0x6000
  /-- The copied table length bounds the loop. -/
  count : w.regs 5 = word body.inputs.val.length
  /-- These are the three words of the selected signing script. -/
  script : w.regs 6 = word len ∧ w.regs 7 = ptr ∧ w.regs 8 = 25
  /-- The earlier selected input index has been restored. -/
  selected : w.regs 9 = word i
  /-- This cursor equals the number of completed header replacements. -/
  cursor : w.regs 10 = word n
  /-- The cursor may reach but never exceed the count. -/
  bound : n ≤ body.inputs.val.length
  /-- Both original lengths and capacities are still present. -/
  fields : SigningFields body w.mem (signingSP + 72)
  /-- Exactly the first n script headers have changed. -/
  data : SigningData body i ptr len n 0 0 w.mem
  /-- Both working areas lie outside the retained caller reads. -/
  frame : SigningFrame z.mem w.mem

/-- Both actual transfers and the reloads reach the first input test. -/
theorem CloneCopied.cursor (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z) :
    ∃ w, CheckedTrace permissions z w ∧ SigningCursor body i ptr code.length z 0 w := by
  have img := entry.signing.after copied.kept.kept
  have safe : DisjointRead signingSP 296 btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨a, init, pc, regs, mem⟩ := signingLocal img.1 img.2.1 safe
    (writable (by decide) (by decide)) (by decide) copied.exit.caller.1
  rw [← copied.exit.pc] at init
  have spill : Framed z.mem a.mem (signingSP + 144) 64 := by
    rw [mem]
    exact signingBody_frame
  have top : a.regs 2 = signingSP := by rw [regs, copied.exit.caller.1]
  obtain ⟨b, second, loc, sp, g, result⟩ :=
    signingBegin (spill.mapped (safe.storeField 144 64 (by decide)) img.1)
      img.2.1 top (safe.storeField 72 64 (by decide)) (readable (by decide))
      (writable (by decide) (by decide)) (by decide) (by decide)
  rw [← pc] at second
  have final : b.mem = signingWork z.mem z.regs := by rw [result, mem]; rfl
  have frame : SigningFrame z.mem b.mem := by rw [final]; exact .work
  have liveImage := entry.signing.after (copied.kept.kept.trans frame.kept)
  obtain ⟨w, last, head, stack, thread, n, len, address, cap, selected, zero, same⟩ :=
    signingCursor liveImage.1 liveImage.2.1 (readable (by decide)) (by decide) sp
  rw [← loc] at last
  have fields : SigningFields body b.mem (signingSP + 72) := by
    rw [final]
    exact .start copied.exit.fields
  obtain ⟨_, _, room, size, ptr, _, _, index⟩ := frame.slots copied.slots
  refine ⟨w, init.trans (second.trans last), head, ⟨stack, ?_⟩, n.trans fields.count,
    ⟨len.trans size, address.trans ptr, cap.trans room⟩, selected.trans index, zero, Nat.zero_le _,
    same.symm ▸ fields, ?_, same.symm ▸ frame⟩
  · rw [thread, g, regs, copied.exit.caller.2]
  rw [same, final]
  exact copied.data

/-- At the final count the checked signed test reaches the mode branch
without accessing the one-past pointer. -/
theorem SigningCursor.exit (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z)
    (loop : SigningCursor body i ptr code.length z body.inputs.val.length w) :
    ∃ a, CheckedTrace permissions w a ∧ a.pc = btcdRV64CalcSignatureHashBase + 360 ∧
      a.regs = w.regs ∧ a.mem = w.mem := by
  have img := entry.signing.after (copied.kept.kept.trans loop.frame.kept)
  obtain ⟨a, path, pc, regs, mem⟩ :=
    signingTest (r := w.regs) img.1 img.2.1 (loop.cursor.trans loop.count.symm)
  rw [← loop.pc] at path
  exact ⟨a, path, pc, regs, mem⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
