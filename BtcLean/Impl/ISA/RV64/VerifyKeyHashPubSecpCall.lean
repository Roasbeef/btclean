import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerifyCalls

/-!
  # The RV64 verifier's two crypto call sites

  The normalizer and verifier share a caller frame and context.
  They both read the signature object. The first also writes that
  object and the second reads the key and digest.

  Checked claims:
  * A reached call with the measured live registers has an aligned private stack.
  * Every following call reuses the same linked context and readable signature.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {script signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

open Core.SecpParse (normalizeResult normalizeCode verifyCode verifyResult)
variable {j k l n o z' : State} {ok : Bool} {site link : Word} {image : Array (BitVec 8)}

/-- The linked service call and the shared arguments at the two verifier sites. -/
structure SecpCall (v a s : State) (site link : Word) (image : Array (BitVec 8)) : Prop where
  /-- The caller executed the checked instructions up to the service. -/
  path : CheckedTrace permissions a s
  /-- The call itself leaves every byte unchanged. -/
  memory : s.mem = a.mem
  /-- The linked symbol is mapped and executable. -/
  text : s.pc = site ∧ Text.Mapped site image s.mem ∧ TextAccess permissions site image.size
  /-- The link names an executable halfword in the verifier. -/
  saved : s.regs 1 = link ∧ TextAccess permissions link 2
  /-- The context occupies the linked read-only region. -/
  context : s.regs 10 = coreRV64SecpContextBase ∧
    Text.Mapped coreRV64SecpContextBase coreRV64SecpContextLoaded s.mem ∧
    coreRV64SecpContextLoaded.size = 208 ∧ Span permissions.readable coreRV64SecpContextBase 208 ∧
    Span (fun a => ¬permissions.writable a) coreRV64SecpContextBase 208
  /-- The caller passes the complete signature object in x11. -/
  object : s.regs 11 = sigObject ∧ Span permissions.readable (s.regs 11) 64
  /-- The verifier's live platform registers and frame pointer are intact. -/
  live : PubLive v.regs s.regs
  /-- The stack is aligned and the private scratch is writable below it. -/
  scratch : (s.regs 2).toNat % 16 = 0 ∧ 0x7000 ≤ (s.regs 2).toNat ∧
    Span permissions.writable 0x7000 ((s.regs 2).toNat - 0x7000) ∧
    DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) (s.regs 11) 64

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At either linked call the unchanged memory supplies the mapped
context, complete signature and disjoint writable scratch. -/
theorem ScriptImage.secpCall (source : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (path : CheckedTrace permissions a s) (mem : s.mem = a.mem)
    (pc : s.pc = site) (mapped : Text.Mapped site image s.mem)
    (ex : TextAccess permissions site image.size)
    (ra : s.regs 1 = link) (ret : TextAccess permissions link 2)
    (ctx : s.regs 10 = coreRV64SecpContextBase) (obj : s.regs 11 = sigObject)
    (live : PubLive v.regs s.regs) : SecpCall v a s site link image := by
  refine ⟨path, mem, ⟨pc, mapped, ex⟩, ⟨ra, ret⟩, ⟨ctx, (source.context size).2.2⟩, ⟨obj, ?_⟩,
    live, ?_⟩
  · rw [obj]
    exact readable (by decide)
  · rw [live.1, obj]
    exact ⟨by decide, by decide, writable (by decide) (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
