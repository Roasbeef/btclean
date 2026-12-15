import BtcLean.Impl.ISA.RV64.EngineWitnessFindChunk

/-!
  # The two RV64 deletion copies

  Checked claims:
  * At either linked call the checked trampoline carries the measured
    source, destination and count to the bounded move.
  * The result retains the earlier bytes and appends the indicated
    interval without changing the saved caller or operands.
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

/-- The checked trampoline and the bounded move resume at the actual
link with the preceding output and precisely this interval appended. -/
theorem FindView.append (view : FindView h bytes s.mem)
    (pc : s.pc = btcdRV64MemmoveTrampolineBase)
    (ret : s.regs 1 = link) (site : link = btcdRV64FindAndDeleteBase + 212 ∨
      link = btcdRV64FindAndDeleteBase + 428)
    (caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000)
    (dst : s.regs 10 = deletionPtr + word output.length)
    (src : s.regs 11 = 0x9000 + word (if cut < 25 then cut else 0))
    (size : s.regs 12 = word (idx - cut)) (bound : idx ≤ 25)
    (fit : output.length ≤ cut) (before : cut ≤ idx)
    (stored : ∀ i (hi : i < output.length), s.mem (deletionPtr + word i) = output[i].toBitVec) :
    ∃ t, FindTrace s t ∧ t.pc = link ∧ t.regs 2 = findSP ∧ t.regs 27 = 0x6000 ∧
      Framed s.mem t.mem deletionPtr 25 ∧
      ∀ i (hi : i < (output ++ findChunk h cut idx).length),
        t.mem (deletionPtr + word i) = (output ++ findChunk h cut idx)[i].toBitVec := by
  have jump := view.code 1 rfl
  obtain ⟨w, path, start, back, top, thread, dest, source, n, same⟩ :=
    patternMoveJump (r := s.regs) jump.1 jump.2.1
  rw [← pc] at path
  have finalLink := back.trans ret
  have sp := top.trans caller.1
  have g := thread.trans caller.2
  have seen : FindView h bytes w.mem := same.symm ▸ view
  obtain ⟨access, data⟩ := seen.chunk (source.trans src) bound
  have count : (w.regs 12).toNat = idx - cut := by
    rw [n, size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have space := bufferSpace (sp := findSP) (buf := deletionPtr) (n := 25)
    (by decide) (by decide) (by decide) (by decide)
  have result : FindMove w
      (resume w 0xdead (LegacyBuffer.move w.mem (w.regs 10) (w.regs 11) (w.regs 12))) := by
    refine ⟨start, finalLink.symm ▸ site, sp, g, seen.code 0 rfl,
      ⟨_, _, ?_, ?_, source.trans src, dest.trans dst⟩, ?_, ?_, rfl⟩
    · split <;> omega
    · omega
    · rw [count]
      exact access
    rw [count, dest, dst]
    exact space.2.1.field _ _ (by omega)
  refine ⟨_, (FindTrace.checked path).tail (.inr result), finalLink, sp, g, ?_, ?_⟩
  · have frame := result.effect.1
    rw [dest, dst, count] at frame
    rw [← same, dest, dst]
    exact fun a k gap => frame _ _ (gap.storeField _ _ (by omega))
  have header : ∀ i (hi : i < output.length),
      w.mem (deletionPtr + word i) = output[i].toBitVec := same.symm ▸ stored
  simp only [resume, dest, dst]
  have width := findChunk_length (cut := cut) view.size bound
  exact LegacyBuffer.move_append header data (count.trans width.symm) (by omega)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
