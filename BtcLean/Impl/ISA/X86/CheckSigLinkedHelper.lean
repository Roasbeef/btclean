import BtcLean.Impl.ISA.X86.CheckSigCheckerJoin
import BtcLean.Impl.ISA.X86.CheckSigHelper
import BtcLean.Impl.ISA.X86.CheckSigLegacyDigest
import BtcLean.Impl.ISA.X86.CheckSigSpending
import BtcLean.Impl.ISA.X86.CheckSigVerify
import BtcLean.Impl.ISA.X86.CheckSigWitnessDigest

/-!
  # Linked x86-64 EvalChecksig for any script code

  The helper is joined with the linked checker, the digest function and
  the public key verifier. What remains are the contracts of the storage
  functions, the SHA-256 services and libsecp256k1.

  Checked claims:
  * The helper returns the reference answer to CHECKSIG for the BASE and
    WITNESS_V0 versions, for every script code within the size bound.
  * Its caller's registers and memory survive, and all storage is given
    back.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs sp o data vecSig ptrSig vecKey ptrKey start checker table tx cache err out : Word}
  {k need cap : Nat} {flags : Script.Flags} {version : SigVersion} {sig key code : List UInt8}
  {ctx : SpendContext} {u : State} {post : State → Prop} {digest : Hash256} {last : UInt8}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The digest function meets the condition of the checker for both
versions. -/
theorem digestCall (sha : lib.Covers (CoreSha.library p)) (ses : Session p H lib S base fs)
    (frame : StackFrame S 61440 224 sp) (inside : Part (sp + o, 32) S)
    (above : 4896 ≤ (o + 4920#64).toNat ∧ (o + 4920#64).toNat + 32 ≤ 2 ^ 64)
    (spend : Spending p H S base checker table tx cache ctx version)
    (hash : ctx.ecdsaSighash code version last.toUInt32 = some digest) :
    DigestCall p H lib post S base k need fs sp (sp + o) tx (word ctx.index)
      (checker + 24#64) (versionWord version) cache (scriptBlocks data cap) data cap code last
      digest.bytes := by
  cases version with
  | base =>
    obtain rfl := Option.some.inj hash
    exact legacyDigest sha ses frame inside above spend.transaction spend.valid spend.one
      spend.oneRange
  | witnessV0 =>
    obtain rfl := Option.some.inj hash
    have object := spend.object
    refine witnessDigest sha ses frame inside above spend.transaction spend.valid ⟨?_, ?_⟩
      (spend.amount rfl) (spend.cached rfl)
    · have read := object.read.field 24 8 (by decide)
      exact ⟨read.1, fun i lt => ⟨read.2 i lt, object.own.field 24 8 (by decide) i lt⟩⟩
    · have away := object.away.reads.field 24 8 (show 24 + 8 ≤ 40 by decide)
      change DisjointRead (S.1 + 0#64) S.2 _ 8
      rwa [BitVec.add_zero]
  | tapscript => simp [SpendContext.ecdsaSighash] at hash

/-- EvalChecksig returns the reference answer with every linked callee.
The blocks of its callers stay live. -/
theorem checkSigLive (heap : lib.Covers (heapLibrary H)) (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (r : Request p H u (k + 21) sp vecSig ptrSig vecKey ptrKey start checker table
      coreAMD64CheckECDSASignatureBase err out flags version sig key code)
    (spend : Spending p H (stackRange sp) u.mem checker table tx cache ctx version)
    (next : ∀ v, Answered H sp u.fsBase err out (readLE u.mem (sp + 184#64) 8) u.regs k u.mem
      (Spend.checkSigAnswer flags ctx version code sig key) v →
      (∀ b n, 0 < n → H.block u.mem b n → H.block v.mem b n) →
      (∀ x, H.taken u.mem x → H.taken v.mem x) → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨sp, rfl⟩ : ∃ x, sp = x + 224#64 := ⟨sp - 224#64, (BitVec.sub_add_cancel _ _).symm⟩
  have outer : StackFrame (stackRange (sp + 224#64)) 65536 184 (sp + 224#64) :=
    ⟨r.room.aligned, .refl⟩
  have ses : Session p H lib (stackRange (sp + 224#64)) u.mem u.fsBase :=
    ⟨heap, r.linked, span_part (S := (_, 65760)) r.room.read (Part.head (by decide))
      (by norm_num [stackRange]), r.room.write, r.tls, r.guard, r.guardAway⟩
  have frame : StackFrame (stackRange (sp + 224#64)) 61440 224 sp :=
    outer.callee rfl (by decide) (by decide) (by decide)
  have at_ : sp + 224#64 + 48#64 = sp + 272#64 := BitVec.add_assoc ..
  refine evalChecksigLive (need := 1) (ctx := ctx) heap r (checkerCall ses outer r.sigVec r.sigSmall
    r.keyVec spend.object r.ecdsa (need := 0) (fun body last digest data cap _ _ hash => ?_)
    fun body last digest data cap split shape _ => ?_) next
  · rw [at_]
    exact digestCall sha ses frame (at_ ▸ outer.slot 48#64 32 (by decide)) (by decide) spend hash
  · obtain ⟨lower, rfl⟩ : ∃ x, sp = x + 176#64 := ⟨sp - 176#64, (BitVec.sub_add_cancel _ _).symm⟩
    refine verifyCall ses spend.secp secp faithful frame shape ?_
    have := r.sigSmall
    rw [split, List.length_append, List.length_singleton] at this
    omega

/-- EvalChecksig returns the reference answer with every linked callee. -/
theorem checkSig (heap : lib.Covers (heapLibrary H)) (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (r : Request p H u (k + 21) sp vecSig ptrSig vecKey ptrKey start checker table
      coreAMD64CheckECDSASignatureBase err out flags version sig key code)
    (spend : Spending p H (stackRange sp) u.mem checker table tx cache ctx version)
    (next : ∀ v, Answered H sp u.fsBase err out (readLE u.mem (sp + 184#64) 8) u.regs k u.mem
      (Spend.checkSigAnswer flags ctx version code sig key) v → Served p lib post v) :
    Served p lib post u :=
  checkSigLive heap sha secp faithful r spend fun v answered _ _ => next v answered

end BtcLean.Impl.ISA.X86.CheckSig
