import BtcLean.Impl.ISA.X86.EngineWitnessSingleReply

/-!
  # Preservation and the exact exceptional hash

  Checked claims:
  * The allocator and checked signing saves preserve the caller.
  * The first byte store gives the exact 32 bytes of Sighash.one.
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

/-- The allocator keeps the signing frame, the transaction and the verifier callers. -/
theorem SingleGrant.keeps (answer : SingleGrant scratch k g) :
    Keeps (bufferKeep signingSP singlePtr) k.mem g.mem :=
  answer.caller.2.2.2.2.2.2.2

/-- The earlier stores and the response preserve external live data. -/
theorem SingleGrant.kept (answer : SingleGrant scratch k g) (req : SingleRequest v k)
    (cut : SigningCut u v 75) : Core.Heap.Preserved live old 296 u.mem g.mem :=
  cut.kept.trans ((singleKeep req.mem).trans
    (bufferExternal (by decide) (by decide) (by decide) answer.keeps))

/-- Both saved caller words survive any permitted allocator stack. -/
theorem SingleGrant.saved (answer : SingleGrant scratch k g) (req : SingleRequest v k)
    (cut : SigningCut u v 75) (entry : LegacyHashAt m body i h bytes method j t u) :
    readLE g.mem (signingSP + 240) 8 = removalSP + 160 ∧
    readLE g.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 := by
  have hold {a : Word} (lo : signingSP.toNat ≤ a.toNat) (hi : a.toNat + 8 ≤ singlePtr.toNat) :
      readLE g.mem a 8 = readLE k.mem a 8 :=
    answer.keeps.read (bufferCaller (by decide) lo hi)
  rw [hold (by decide) (by decide), hold (by decide) (by decide)]
  exact req.saved cut entry

/-- Setting byte zero to one in the returned array yields the
exceptional legacy digest byte for byte. -/
theorem SingleGrant.constant (answer : SingleGrant scratch k g) :
    ∀ i (hi : i < Script.Sighash.one.bytes.length),
      storeLE 1 g.mem singlePtr 1 (singlePtr + word i) =
        Script.Sighash.one.bytes[i].toBitVec := by
  rw [Script.Sighash.one_bytes]
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    simp only [List.length_cons, List.length_replicate] at hi
    have no : ¬(singlePtr + word (i+1) - singlePtr).toNat < 1 := by
      rw [BitVec.add_comm singlePtr, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [storeLE, ite_eq_right no, answer.zero (i+1) hi, List.getElem_cons_succ,
      List.getElem_replicate]
    rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
