import BtcLean.Impl.ISA.X86.EngineWitnessCloneCall

/-!
  # The signing frame above the transaction copy

  Checked claims:
  * The full hash type, masked mode, transaction, selected index,
    slice header, saved BP and outer return remain in the caller.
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

variable {code : List UInt8} {pos : Nat}

/-- The words live across the transaction copy, excluding the child link. -/
def CloneSlots (ptr : Word) (n i : Nat) (method : UInt8) (m : Memory) : Prop :=
  (readLE m (signingSP + 52) 4).truncate 32 =
    (signingMode (method.toBitVec.zeroExtend 64)).truncate 32 ∧
  readLE m (signingSP + 56) 8 = 25 ∧ readLE m (signingSP + 64) 8 = word n ∧
  readLE m (signingSP + 136) 8 = ptr ∧
  readLE m (signingSP + 240) 8 = removalSP + 160 ∧
  readLE m (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 ∧
  (readLE m (signingSP + 280) 4).truncate 32 = method.toBitVec.zeroExtend 32 ∧
  readLE m (signingSP + 288) 8 = window 0 + 8 ∧
  readLE m (signingSP + 296) 8 = word i

/-- The three spills and the link are confined to the low caller area. -/
theorem CloneCall.frame (call : CloneCall t a) : Framed t.mem a.mem signingSP 144 := by
  intro addr width gap
  rw [call.mem, DisjointRead.read_store (by simpa using gap.storeField 0 8 (by decide))]
  have saved : Framed t.mem (cloneSpills t.mem signingSP t.regs) signingSP 144 := by
    unfold cloneSpills
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  exact saved _ _ gap

private theorem highSlot {off : Word} {width : Nat} (call : CloneCall t a)
    (exit : StripReturned ptr code v t) (lo : 144 ≤ off.toNat)
    (hi : off.toNat + width ≤ 304) :
    readLE a.mem (signingSP + off) width = readLE v.mem (signingSP + off) width := by
  have small : signingSP.toNat < 0x8000 := by decide
  have early : (Next.frame stripSP).toNat + 352 ≤ signingSP.toNat + 144 := by decide
  have h : (signingSP + off).toNat = signingSP.toNat + off.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  rw [call.frame _ _ (separate (by decide) (by omega) (.inl (by omega)))]
  exact exit.frame _ _ (separate (by decide) (by omega) (.inl
    (by omega)))

/-- The published words include both the full four-byte method and
the low-five-bit mode used for the earlier branch. -/
theorem CloneCall.slots (call : CloneCall t a)
    (exit : StripReturned ptr code v t) (cut : SigningCut u v 107)
    (entry : LegacyHashAt m body i h bytes method j s u) :
    CloneSlots ptr code.length i method a.mem := by
  obtain ⟨di, tx, idx⟩ := entry.call.args
  obtain ⟨bp, link⟩ := exit.saved cut entry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.mem, cloneSpills]
    iterate 4 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rw [exit.frame _ _ (separate (by decide) (by decide) (by decide)), cut.mem,
      signingSaved, di]
    exact Btcd.RiscV.readLE_store32 ..
  · rw [call.mem, cloneSpills, DisjointRead.read_store (separate (by decide)
      (by decide) (by decide)), readLE_store64, exit.args.2.2]
  · rw [call.mem, cloneSpills]
    iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rw [readLE_store64, exit.args.2.1]
  · rw [call.mem, cloneSpills]
    iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rw [readLE_store64, exit.args.1]
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), bp]
  · rw [call.frame _ _ (separate (by decide) (by decide) (by decide)), link]
  · rw [highSlot call exit (by decide) (by decide), cut.mem, signingSaved, signingSpills]
    iterate 3 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rw [di, Btcd.RiscV.readLE_store32]
    simp
  · rw [highSlot call exit (by decide) (by decide), cut.mem, signingSaved, signingSpills]
    iterate 2 rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide))]
    rw [readLE_store64, tx]
  rw [highSlot call exit (by decide) (by decide), cut.mem, signingSaved, signingSpills,
    DisjointRead.read_store (separate (by decide) (by decide) (by decide)), readLE_store64, idx]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
