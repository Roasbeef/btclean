import BtcLean.Impl.ISA.X86.EngineWitnessFindChunk

/-!
  # The byte effect of the x86-64 scan copy

  Checked claims:
  * Either measured copy call appends its original script interval
    after the retained bytes, touching only the fresh allocation.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The runtime consumes the real return address. The measured
count and actual source and destination append exactly the retained
interval, preserving the previous output and caller memory. -/
theorem FindView.append (view : FindView h bytes s.mem)
    (pc : s.pc = btcdAMD64MemmoveBase)
    (ret : readLE s.mem findSP 8 = link)
    (site : link = btcdAMD64FindAndDeleteBase + 315 ∨
      link = btcdAMD64FindAndDeleteBase + 703)
    (caller : s.regs 4 = findSP ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
      s.regs 46 = 0 ∧ s.regs 47 = 0)
    (dst : s.regs 0 = deletedPtr + word output.length)
    (source : s.regs 3 = 0x9000 + word (if cut < 25 then cut else 0))
    (size : s.regs 1 = word (idx - cut)) (bound : idx ≤ 25)
    (fit : output.length ≤ cut) (before : cut ≤ idx)
    (stored : ∀ i (hi : i < output.length), s.mem (deletedPtr + word i) = output[i].toBitVec) :
    ∃ t, FindMove s t ∧ t.pc = link ∧
      t.regs 4 = findSP + 8 ∧ t.regs 5 = findSP + 120 ∧ t.regs 14 = 0x6000 ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      Framed s.mem t.mem deletedPtr 25 ∧
      ∀ i (hi : i < (output ++ findChunk h cut idx).length),
        t.mem (deletedPtr + word i) = (output ++ findChunk h cut idx)[i].toBitVec := by
  obtain ⟨access, data⟩ := view.chunk source bound
  have count : (s.regs 1).toNat = idx - cut := by
    rw [size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have space := bufferSpace (sp := findSP) (ptr := deletedPtr) (n := 25)
    (by decide) (.inr ⟨rfl, le_rfl⟩)
  have linkAt := (show readLE s.mem (s.regs 4) 8 = link by rw [caller.1, ret])
  have result : FindMove s
      (resume s 0xdead (LegacyBuffer.move s.mem (s.regs 0) (s.regs 3) (s.regs 1))) := by
    refine ⟨pc, view.code.code 0 rfl, ⟨caller.1, caller.2.2.1⟩,
      ⟨by rw [caller.1]; exact readable (by decide), by rw [linkAt]; exact site⟩,
      ⟨_, _, ?_, ?_, source, dst⟩, ?_, rfl⟩
    · split <;> omega
    · omega
    rw [count, dst]
    exact ⟨access, space.2.1.field _ _ (by omega)⟩
  refine ⟨_, result, linkAt, congrArg (· + 8) caller.1, caller.2.1, caller.2.2.1,
    caller.2.2.2.1, caller.2.2.2.2, ?_, ?_⟩
  · have frame := result.effect.1
    rw [dst, count] at frame
    rw [dst]
    exact fun a k gap => frame _ _ (gap.storeField _ _ (by omega))
  simp only [resume, dst]
  have width := findChunk_length (cut := cut) view.size bound
  exact LegacyBuffer.move_append stored data (count.trans width.symm) (by omega)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
