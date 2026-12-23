import BtcLean.Impl.ISA.RV64.EngineWitnessShaReply

/-!
  # The concrete RV64 SHA-256 service

  Checked claims:
  * The memory contract also covers a caller with a zero byte count.
  * The primitive's ABI permits arbitrary volatile register and
    lower callee stack contents. The saved link is protected.
  * The concrete reply satisfies the contract for every scratch
    memory and retains the three actual input words.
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

/-- The incoming link and everything outside scratch and result
storage are protected. The argument slots follow the 32-byte result. -/
def shaLive (sp x : Word) : Prop :=
  shaScratch ≤ (x - 0x7000).toNat ∧ 56 ≤ (x - (sp + 8)).toNat

/-- The modeled primitive returns to the caller and supplies the digest
of the actual argument bytes. No Script data enter this contract. -/
structure ShaReturned (u back : State) : Prop where
  /-- The caller's stack pointer, goroutine pointer and protected bytes survive. -/
  abi : Next.Resumes (shaLive (u.regs 2)) u back
  /-- The three original slice words are in their spill slots. -/
  spills : SliceAt back.mem (u.regs 2 + 40) (u.regs 10) (u.regs 11) (u.regs 12)
  /-- The primitive returns the SHA-256 bytes of its input memory. -/
  output : ∀ j : Nat, j < 32 →
    back.mem (u.regs 2 + 8 + word j) = shaOutput u (u.regs 2 + 8 + word j)

private theorem arguments (u : State) :
    SliceAt (shaArgs u) (u.regs 2 + 40) (u.regs 10) (u.regs 11) (u.regs 12) := by
  simp (disch := decide) only [SliceAt, shaArgs, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  exact ⟨Scan.read_eight _ _ _, Scan.read_eight _ _ _, Scan.read_eight _ _ _⟩

private theorem effect (scratch : Memory) (u : State) :
    Keeps (shaLive (u.regs 2)) u.mem (shaMemory scratch u) := by
  intro a held
  have gap : DisjointRead (u.regs 2 + 8) 56 a 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact held.2
  have spills : DisjointRead (u.regs 2 + 40) 24 a 1 := by
    rw [show u.regs 2 + 40 = u.regs 2 + 8 + word 32 by rw [BitVec.add_assoc]; rfl]
    exact gap.storeField 32 24 (by decide)
  have data : DisjointRead (u.regs 2 + 8) 32 a 1 :=
    fun j hj => le_trans (by decide : 32 ≤ 56) (gap j hj)
  rw [shaMemory, ite_eq_right (Nat.not_lt_of_le held.1)]
  have h := (shaArgs_framed u).byte spills (show 0 < 1 by decide)
  have h' := (ShaReply.framed u.mem (u.regs 10) (u.regs 11) (u.regs 2 + 8)).byte
    data (show 0 < 1 by decide)
  simp only [word, BitVec.add_zero] at h h'
  exact h.trans h'

/-- At the measured SHA stack pointer the ordinary memory effect
restores the three input words and returns the computed digest for
any argument length, including zero. -/
theorem shaStackReturned (stack : u.regs 2 = hashBase old + 16) (scratch : Memory)
    (same : Framed (shaArgs u) (shaMemory scratch u) 0x7000 shaScratch)
    (writes : Framed (shaOutput u) (shaArgs u) (u.regs 2 + 40) 24) :
    ShaReturned u (resume u 0xdead (shaMemory scratch u)) := by
  have gap : DisjointRead 0x7000 shaScratch (u.regs 2 + 8) 56 := by
    rw [stack]
    exact separate (by decide) (by decide) (by decide)
  have saved := arguments u
  have kept := effect scratch u
  generalize shaMemory scratch u = heap at same kept ⊢
  refine ⟨⟨rfl, rfl, rfl, kept⟩, ?_, ?_⟩
  · have away : DisjointRead 0x7000 shaScratch (u.regs 2 + 40) 24 := by
      rw [stack]
      exact separate (by decide) (by decide) (by decide)
    exact ⟨(same _ _ (away.field 0 8 (by decide))).trans saved.1,
      (same _ _ (away.field 8 8 (by decide))).trans saved.2.1,
      (same _ _ (away.field 16 8 (by decide))).trans saved.2.2⟩
  intro j hj
  exact (same.byte gap (show j < 56 by omega)).trans
    (writes.byte (DisjointRead.atOffsets (u.regs 2) (by decide)) hj)

/-- Each reached request gets a conforming answer, even with all of
the lower callee stack overwritten and volatile registers clobbered. -/
theorem ShaRequest.serve (req : ShaRequest u) (scratch : Memory) :
    ∃ back, shaReply scratch u = some back ∧ ShaReturned u back := by
  exact ⟨_, req.reply scratch,
    shaStackReturned req.stack scratch (shaMemory_scratch scratch u) (shaArgs_framed u)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
