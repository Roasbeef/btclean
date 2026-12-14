import BtcLean.Impl.ISA.X86.EngineWitnessCheckSigKey

/-!
  # The two x86-64 CHECKSIG pops in script order

  Checked claims:
  * After the key pop, the first unlocking item is the only one left.
  * The signature is returned in registers and the key remains in
    the actual handler frame.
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

/-- The first call drops one key slot. Its returned slice is saved
above the second call's link. -/
def beforeSignature (s : State) (sig : List UInt8) (signature key : Script.Token) : Memory :=
  savePublicKey (nippedWith (checkSaved s.mem checkFrame (window 0) (s.regs 5))
      checkFrame (window 0) (checkFrame + 1344) 1)
    checkFrame (sliceBase 0xc000 signature.byteSize sig.length key.opcode)
      (word key.data.length) (sliceCapacity signature.byteSize sig.length key.opcode)

/-- Outside the handler frame and the updated depth all bytes still
agree with the state at opcode entry. -/
theorem beforeSignature_keep {a : Word} {n : Nat} (s : State)
    (frame : DisjointRead checkFrame 1400 a n) (depth : DisjointRead (window 0 + 296) 8 a n) :
    readLE (beforeSignature s sig signature key) a n = readLE s.mem a n := by
  have spill (m : Memory) (ptr len cap : Word) :
      Framed m (savePublicKey m checkFrame ptr len cap) checkFrame 1400 := by
    unfold savePublicKey
    iterate 4
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  erw [beforeSignature, spill _ _ _ _ _ _ frame, nippedWith, depth.read_store,
    (frame.storeField 280 8 (by decide)).read_store, checkSaved_frame s _ _ frame]

/-- Both linked nipN calls return nil errors. The signature uses
the first input slot and its original length and capacity. -/
def CheckTaken (sig : List UInt8) (signature key : Script.Token) (s t : State) : Prop :=
  ∃ back call, KeyTaken sig signature key s back ∧ CheckedTrace permissions back call ∧
    call.pc = btcdAMD64NipNBase ∧ call.mem = beforeSignature s sig signature key ∧
    call.fsBase = s.fsBase ∧ call.regs 46 = 0 ∧ call.regs 47 = 0 ∧
    CheckTake 0 (btcdAMD64OpcodeCheckSigBase + 113)
      (sliceBase 0xc000 0 sig.length signature.opcode)
      (word signature.data.length) (sliceCapacity 0 sig.length signature.opcode) call t

/-- The first pop selects the key. Its actual nil error leads to
the next checked pop on the same stack at depth one. -/
theorem CheckSigCall.takeBoth (call : CheckSigCall m sig h signature key v s)
    (code : CheckSigCode s.mem) : ∃ out, CheckTaken sig signature key s out := by
  obtain ⟨back, first⟩ := call.takeKey code
  obtain ⟨_, _, _, _, _, _, _, head, sigItem, _⟩ := call
  obtain ⟨u, path, _, mem, fs, lo, hi, pop⟩ := id first
  have path := path.trans pop.trace
  obtain ⟨_, pc, top, base, g, tls, l, high, heap, ptr, len, cap, ok, _⟩ := pop
  rw [mem] at heap
  have saved : readLE back.mem (checkFrame + 1008) 8 = window 0 + 288 := by
    rw [heap]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [nippedWith, checkSaved, DisjointRead.read_store, readLE_store64]
  have write : UserSpan permissions.writable checkFrame 1400 := writable (by decide) (by decide)
  have ex := code.handler.2.1
  have run := checkSecond (f := back.flags) (fs := back.fsBase)
    (Eval.preserve path code.handler.1 ex) ex (missesText write ex) write
    (readable (by decide)) top ok saved
  rw [← pc] at run
  obtain ⟨_, w, step, addr, rsp, bp, gg, seg, left, right, arg, idx, stored⟩ := run
  rw [heap, ptr, len, cap] at stored
  have heap : w.mem = beforeSignature s sig signature key := stored
  have keep {a : Word} {n : Nat} (safe : DisjointRead checkFrame 1400 a n)
      (apart : DisjointRead (window 0 + 296) 8 a n) :
      readLE w.mem a n = readLE s.mem a n := by
    rw [heap, beforeSignature_keep s safe apart]
  have main : SliceAt w.mem (window 0 + 288) (window 2) (word (0 + 1)) 1003 := by
    refine ⟨(keep ?_ ?_).trans head.1, ?_, (keep ?_ ?_).trans head.2.2⟩
    case refine_3 =>
      rw [heap]
      change readLE _ (window 0 + 296) 8 = word 1
      simp (disch := exact separate (by decide) (by decide) (by decide))
        only [beforeSignature, savePublicKey, nippedWith, DisjointRead.read_store, readLE_store64]
    all_goals exact separate (by decide) (by decide) (by decide)
  have slot := sigItem.header
  have slice : SliceAt w.mem (StackPush.slot (window 2) 0)
      (sliceBase 0xc000 0 sig.length signature.opcode)
      (word signature.data.length) (sliceCapacity 0 sig.length signature.opcode) := by
    refine ⟨(keep ?_ ?_).trans slot.1, (keep ?_ ?_).trans slot.2.1, (keep ?_ ?_).trans slot.2.2⟩
    all_goals exact separate (by decide) (by decide) (by decide)
  have image := code.nip
  obtain ⟨out, ret⟩ := checkTake
    (target := btcdAMD64OpcodeCheckSigBase + 113)
    ⟨Eval.preserve (path.trans step) image.1 image.2.1, image.2⟩
    addr rsp (bp.trans base) (gg.trans g)
    ((keep (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans code.guard)
    arg idx main (by decide) slice
    (by rw [stored]; exact readLE_store64 ..) (by decide)
  exact ⟨out, back, w, first, step, addr, heap, seg.trans (tls.trans fs),
    left.trans (l.trans lo), right.trans (high.trans hi), ret⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
