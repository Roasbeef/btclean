import BtcLean.Impl.ISA.X86.VerifyUnlockDerSaved

/-!
  # Reaching the x86-64 compact signature initializer

  The actual lax DER parser reaches the primitive with four aligned
  stores behind it. Its stack input is disjoint from both the link
  and the destination, which lies in the caller's second object.

  Checked claims:
  * The entire 64-byte request and its permissions follow from the
    checked DER entry for every admitted signature length.
  * The original length and all DER return words remain available.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

variable {e q w out : State}

/-- The reached compact parser sees the exact initialization input
and the saved DER state needed for the next checked instructions. -/
structure AtCompact (e w : State) : Prop where
  /-- The DER parser executed up to its actual call. -/
  path : CheckedTrace permissions e w
  /-- This is the bounded initialization request. -/
  request : CompactRequest w
  /-- The signature length remains in the nonvolatile RBX. -/
  length : w.regs 3 = e.regs 2
  /-- The source, result and compact buffer pointers survive the call. -/
  pointers : w.regs 5 = e.regs 6 ∧ w.regs 12 = e.regs 7 ∧ w.regs 13 = derSP
  /-- The higher nonvolatile registers are unchanged. -/
  kept : w.regs 14 = e.regs 14 ∧ w.regs 15 = e.regs 15
  /-- The thread base is unchanged. -/
  thread : w.fsBase = 0x6000
  /-- The DER routine can later check its guard and restore its caller. -/
  saved : DerSaved e w.mem
  /-- The DER saves and zeroed input stop below the public key. -/
  beforeKey : Scan.Framed e.mem w.mem 0x27000 848
  /-- Nothing above the local scratch and output region changed. -/
  frame : Scan.Framed e.mem w.mem 0x27000 984

/-- The actual DER call issues a compact request on exactly 64 cleared
bytes, with the original signature length retained in RBX. -/
theorem AtDerEntry.compact [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtDerEntry signature y b e) (source : Source hash y.mem deep)
    (size : hash.length = 20) : ∃ w, AtCompact e w := by
  have images := (source.afterVerifier h.frame).parsers size
  obtain ⟨mapped, ex⟩ := images.der
  obtain ⟨_, a, p1, pc1, fs1, mem1, top, len, obj, ctx, localAt, a14, a15, lo, hi, a5, a12⟩ :=
    saveDer (f := e.flags) (fs := e.fsBase) (sp := derSP) mapped ex h.stack.1
      (writable (by decide) (by decide)) (by rw [h.thread.1]; exact readable (by decide))
      (by rw [h.thread.1]; exact separate (by decide) (by decide) (by decide))
      images.slot.2 images.slot.1 (separate (by decide) (by decide) (by decide))
  rw [show coreAMD64ParseDerLaxBase + 0 = coreAMD64ParseDerLaxBase by decide, ← h.pc] at p1
  have first : CheckedTrace permissions e a := p1
  have image := Eval.preserve first mapped ex
  obtain ⟨_, c, p2, pc2, fs2, mem2, here, inputAt, n, dst, arg, c14, c15, c5, c12, c13⟩ :=
    clearInput (f := a.flags) (fs := a.fsBase) image ex top localAt lo hi
      (writable (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  rw [← pc1] at p2
  have second : CheckedTrace permissions a c := p2
  obtain ⟨_, w, p3, pc3, fs3, mem3, sp', src, count, output, loaded, w14, w15, w5, w12, w13⟩ :=
    callCompact (r := c.regs) (f := c.flags) (fs := c.fsBase)
      (Eval.preserve second image ex) ex (by rw [here]; exact writable (by decide) (by decide))
  rw [← pc2] at p3
  have trace : CheckedTrace permissions e w := first.trans (second.trans p3)
  rw [here] at sp' mem3
  rw [h.thread.1] at mem1
  have low : Scan.Framed a.mem w.mem 0x27000 784 := by
    rw [mem3, mem2]
    intro addr width gap
    exact ((gap.storeField 712 8 (by decide)).read_store _ _).trans
      (Eval.PubKey.cleared_frame a.mem derSP addr width (gap.storeField 720 64 (by decide)))
  have beforeKey : Scan.Framed e.mem w.mem 0x27000 848 := by
    intro addr width gap
    rw [low _ _ (fun j hj => (by decide : 784 ≤ 848).trans (gap j hj)), mem1]
    exact derSaves_frame _ derSP _ _ _ _ (gap.storeField 720 120 (by decide))
  have frame : Scan.Framed e.mem w.mem 0x27000 984 := fun _ _ clear =>
    beforeKey _ _ (fun j hj => (by decide : 848 ≤ 984).trans (clear j hj))
  have after := (source.afterVerifier (nestedFrame h.frame frame)).parsers size
  have result := output.trans (dst.trans (obj.trans h.args.1))
  have input := src.trans inputAt
  refine ⟨w, trace, ⟨?_, sp', result, input⟩, count.trans (n.trans len),
    ⟨w5.trans (c5.trans a5), w12.trans (c12.trans a12), w13.trans (c13.trans localAt)⟩,
    ⟨w14.trans (c14.trans a14), w15.trans (c15.trans a15)⟩,
    fs3.trans (fs2.trans (fs1.trans h.thread.1)), ?_, beforeKey, frame⟩
  · refine ⟨pc3, after.compact, ⟨loaded.trans (arg.trans ctx), after.context⟩,
      ⟨trace.direction.trans h.thread.2, by rw [sp']; decide⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp', mem3]
      exact ⟨Scan.read_eight .., readable (by decide), by decide⟩
    · rw [sp']
      exact ⟨by decide, writable (by decide) (by decide)⟩
    · rw [result]
      exact writable (by decide) (by decide)
    · rw [input]
      refine ⟨readable (by decide), ?_⟩
      intro j hj
      have pushed : Scan.Framed c.mem w.mem (derSP - 8) 8 := by
        rw [mem3]
        exact fun _ _ gap => gap.read_store _ _
      have gap : DisjointRead (derSP - 8) 8 derSP zero.length :=
        separate (by decide) (by decide) (by decide)
      rw [pushed.byte gap hj, mem2]
      exact cleared_bytes _ _ j hj
    rw [result, input, sp']
    exact ⟨separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩
  apply DerSaved.afterClear _ low
  rw [mem1]
  exact h.savedWords

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
