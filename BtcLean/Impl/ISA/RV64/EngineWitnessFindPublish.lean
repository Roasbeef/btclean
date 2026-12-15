import BtcLean.Impl.ISA.RV64.ExecuteRemovalReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessFindScan

/-!
  # Publishing the retained slice after a deletion

  Checked claims:
  * The three writes preserve both source operands, both links and
    every emitted byte.
  * The final copy is still called, with an empty source, and returns
    the exact slice header and unchanged output at +428.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The final local stores leave the array and caller frame unchanged. -/
theorem findFinal_frame :
    Framed m (findFinal m findSP deletionPtr n) (findSP + 8) 112 := by
  unfold findFinal
  rw [show findSP + 112 = findSP + 8 + 104 by decide,
    show findSP + 96 = findSP + 8 + 88 by decide,
    show findSP + 88 = findSP + 8 + 80 by decide]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The three actual words of the published header survive the final move. -/
theorem findFinal_read (frame : Framed (findFinal m findSP deletionPtr n) heap deletionPtr 25) :
    readLE heap (findSP + 112) 8 = deletionPtr ∧
    readLE heap (findSP + 88) 8 = word n ∧ readLE heap (findSP + 96) 8 = 25 := by
  unfold Framed at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  unfold findFinal
  refine ⟨?_, Scan.read_eight _ _ _, ?_⟩
  · iterate 2 rw [DisjointRead.read_store (by apply separate <;> decide)]
    exact Scan.read_eight _ _ _
  rw [DisjointRead.read_store (by apply separate <;> decide)]
  exact Scan.read_eight _ _ _

/-- The zero-length final move still passes its measured arguments
through the checked trampoline. The result and header cover all
retained bytes, including the last CHECKSIG. -/
theorem FindLast.publish (last : FindLast h bytes output true s)
    (site : t.pc = btcdRV64FindAndDeleteBase + 336)
    (top : t.regs 2 = findSP) (thread : t.regs 27 = 0x6000) (same : t.mem = s.mem) :
    ∃ v, FindTrace t v ∧ FindFrame t.mem v.mem ∧ v.pc = btcdRV64FindAndDeleteBase + 428 ∧
      v.regs 2 = findSP ∧ v.regs 27 = 0x6000 ∧
      readLE v.mem (findSP + 112) 8 = deletionPtr ∧
      readLE v.mem (findSP + 88) 8 = word output.length ∧
      readLE v.mem (findSP + 96) 8 = 25 ∧
      ∀ i (hi : i < output.length), v.mem (deletionPtr + word i) = output[i].toBitVec := by
  have code := last.view.code 4 rfl
  obtain ⟨_, len, cap, pos, n, ptr⟩ := last.saved
  obtain ⟨_, _, program, size, capacity, _⟩ := last.view.slots
  obtain ⟨u, path, pc, sp, g, fromAt, length, room, dest, src, empty, mem⟩ :=
    findTail (n := output.length) code.1 code.2.1 (readable (by decide)) (by decide)
      top program size capacity pos n len cap ptr last.room
  rw [← site, ← same] at path
  have copy := code
  rw [← mem] at copy
  obtain ⟨w, steps, jump, back, stack, caller, dst, source, count, saved⟩ :=
    findPublish copy.1 copy.2.1 (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (by decide) sp fromAt length room dest src empty
  rw [← pc] at steps
  rw [mem, ← same] at saved
  have locals : Framed t.mem w.mem (findSP + 8) 112 := by rw [saved]; exact findFinal_frame
  have before : FindFrame t.mem w.mem := .locals locals
  have view := last.view.after (by rw [same] at before; exact before)
  have stored : ∀ i (hi : i < output.length),
      w.mem (deletionPtr + word i) = output[i].toBitVec := by
    intro i hi
    have keep : w.mem (deletionPtr + word i) = t.mem (deletionPtr + word i) :=
      locals.byte (separate (by decide) (by decide) (by decide))
        (hi.trans_le last.room)
    rw [same] at keep
    exact keep.trans (last.stored i hi)
  obtain ⟨v, move, atRet, frame, go, outside, data⟩ :=
    view.append (idx := 25) (cut := 25) jump back (.inr rfl)
      ⟨stack, caller.trans (g.trans thread)⟩ dst (by rw [source]; rfl) count
      le_rfl last.room le_rfl stored
  have after := before.trans (.output outside)
  rw [saved] at outside
  obtain ⟨pointer, width, reserve⟩ := findFinal_read outside
  refine ⟨v, (FindTrace.checked (path.trans steps)).trans move, after,
    atRet, frame, go, pointer, width, reserve, ?_⟩
  simpa [findChunk] using data

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
