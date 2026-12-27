import BtcLean.Impl.ISA.RV64.CoreCheckerJoin
import BtcLean.Impl.ISA.RV64.CoreHelper
import BtcLean.Impl.ISA.RV64.CoreSpending
import BtcLean.Impl.ISA.RV64.CoreWitnessDigest

/-!
  # Linked RV64 EvalChecksig for any script code

  The helper is joined with the linked checker, the digest function and
  the public key verifier. What remains are the contracts of the storage
  functions, the SHA-256 services and libsecp256k1.

  Checked claims:
  * The helper returns the reference answer to CHECKSIG for the BASE and
    WITNESS_V0 versions, for every script code within the size bound.
  * Its caller's registers and memory survive, and all storage is given
    back.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell sp object data ptrSig ptrKey start checker table tx cache : Word} {E : HelperCall}
  {k need cap : Nat} {version : SigVersion} {sig key code : List UInt8}
  {ctx : CheckContext} {u : State} {post : State → Prop} {digest : Hash256} {last : UInt8}
  {encode : Point → Vector UInt8 64} {sign : Nat → Nat → Vector UInt8 64}

/-- The digest function meets the condition of the checker for both
versions. -/
theorem digestCall (sha : lib.Covers (CoreSha.library p)) (ses : Session p H lib S base cell)
    (frame : StackFrame S 61440 224 sp) (inside : Part (object, 32) S)
    (above : Apart (checkRange sp) (object, 32)) (align : object.toNat % 8 = 0)
    (small : code.length < 2 ^ 30)
    (spend : Spending p H lib S base checker table tx cache ctx version)
    (hash : ctx.ecdsaSighash code version last.toUInt32 = some digest) :
    DigestCall p H lib post S base k need sp object tx (word ctx.index) (checker + 24#64)
      (versionWord version) cache (scriptBlocks data cap) data cap code last digest.bytes := by
  cases version with
  | base =>
    obtain rfl := Option.some.inj hash
    exact legacyDigest sha ses frame inside above align spend.constants spend.transaction
      spend.valid small
  | witnessV0 =>
    obtain rfl := Option.some.inj hash
    have held := spend.object
    refine witnessDigest sha ses frame inside above align spend.constants spend.transaction
      spend.valid ⟨?_, ?_⟩ ?_ (spend.amount rfl) (spend.cached rfl)
    · have read := held.read.field 24 8 (by decide)
      exact ⟨read.1, fun i lt => ⟨read.2 i lt, held.own.field 24 8 (by decide) i lt⟩⟩
    · have away := held.away.reads.field 24 8 (show 24 + 8 ≤ 40 by decide)
      change DisjointRead (S.1 + 0#64) S.2 _ 8
      rwa [BitVec.add_zero]
    · have := held.even
      rw [BitVec.toNat_add]
      simp only [BitVec.reduceToNat]
      omega
  | tapscript => simp [Script.SpendContext.ecdsaSighash] at hash

/-- EvalChecksig returns the reference answer with every linked callee.
The blocks of its callers stay live. -/
theorem checkSig (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode sign)) (faithful : Faithful encode sign)
    (ses : Session p H lib (helperRange E.sp) u.mem E.cell)
    (r : HelperRequest p H u (k + 21) E ptrSig ptrKey start table checkRule sig key code)
    (spend : Spending p H lib (helperRange E.sp) u.mem E.checker table tx cache ctx E.version)
    (next : ∀ v, Answered H E k u.mem
      (Spend.checkSigAnswerBy E.flags ctx E.version code sig key) v →
      (∀ b n, 0 < n → H.block u.mem b n → H.block v.mem b n) →
      (∀ x, H.taken u.mem x → H.taken v.mem x) → Served p lib post v) :
    Served p lib post u := by
  have outer : StackFrame (helperRange E.sp) 65536 240 E.sp := ⟨r.aligned, .refl⟩
  have split : E.sp - 224#64 + 224#64 = E.sp := BitVec.sub_add_cancel _ _
  have frame : StackFrame (helperRange E.sp) 61440 224 (E.sp - 224#64) :=
    outer.callee split.symm (by decide) (by decide) (by decide)
  have inside : Part (E.sp + 56#64, 32) (helperRange E.sp) := outer.slot 56 32 (by decide)
  have above : Apart (checkRange (E.sp - 224#64)) (E.sp + 56#64, 32) :=
    apart_under (k := 61664) (by
      rw [BitVec.sub_sub]
      exact BitVec.sub_add_cancel _ _) (by decide) (by decide)
  have align : (E.sp + 56#64).toNat % 8 = 0 := (outer.room ses).even 56 8 (by decide)
  have short : (Script.ecdsaScriptCode E.version code sig).length < 2 ^ 30 := by
    have limit := r.limit
    unfold slack heapLimit at limit
    refine lt_of_le_of_lt (b := code.length) ?_ (by omega)
    unfold Script.ecdsaScriptCode
    split
    · exact Script.findAndDelete_length_le ..
    · exact le_rfl
  have call := checkerCall (post := post) (k := k) (need := 0) (ctx := ctx) (key := key)
    (sig := sig) (code := Script.ecdsaScriptCode E.version code sig) (back := helperEntry + 530)
    ses spend.secp secp faithful (size := 240) (by rw [split]; exact outer) (by decide) inside
      above r.sigVec r.sigSmall
    r.keyVec spend.object spend.kind r.ecdsa fun body last digest data cap _ _ hash =>
      digestCall sha ses frame inside above align short spend hash
  rw [split] at call
  exact evalChecksig (need := 1) ses r call next

end BtcLean.Impl.ISA.RV64.CoreSpend
