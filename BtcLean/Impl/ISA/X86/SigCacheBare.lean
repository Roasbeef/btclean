import BtcLean.Impl.ISA.X86.EngineVerdict
import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.SigCacheChecks

/-!
  # Bare spends on x86-64 with btcd's signature cache

  `EngineCaller.spendsBy` holds for any family of caches for which CheckSignature
  meets its contract. This module gives it for the caches that btcd's engine can
  hold: nil, or a cache whose Exists finds only checks that pass and whose Add
  returns. The code of the cache and of memmove is linked, and the verifier has
  enough stack and heap below the extra frames of the cache.

  Checked claims:
  * The contract of CheckSignature for a set of caches gives it for any subset.
  * For every spend in which neither the P2SH rule nor the witness rule takes
    part, and for every P2SH spend without a witness, NewEngine returns an engine
    and Execute agrees with the full Script check, also when the caller passes
    such a cache.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (invoke)
open BtcLean.Impl.ISA.X86.Loop (Bare Fees LoopImage)
open BtcLean.Script
open BtcLean.Serialize

/-- The contract of CheckSignature for the caches that `C` allows gives it for
the caches that a smaller `C'` allows. -/
theorem SigCache.Checks.weaken {p : Permissions} {lib : Library} {H : GoHeap}
    {depth fee : Nat} {I : Word → Prop} {start : Memory} {C C' : Word → Prop}
    (h : SigCache.Checks p lib H depth fee I start C) (sub : ∀ x, C' x → C x) :
    SigCache.Checks p lib H depth fee I start C' :=
  fun s a key der msg enter allowed => h s a key der msg enter (sub _ allowed)

namespace NewEngine

/-- The caches that btcd's engine may hold for the inputs `K` and the memory
`heap`: nil, or a cache that finds only checks that pass, with the code of
memmove linked. -/
def HeldWith (p : Permissions) (lib : Library) (H : GoHeap) (dc feeC : Nat)
    (K : Word → Prop) (heap : Memory) (sc : Word) : Prop :=
  SigCache.Held p lib H dc feeC K heap sc ∧
    Linked p K heap (btcdAMD64MemmoveBase, btcdAMD64Memmove)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra : Word}
  {i : Nat} {sig pk : List UInt8} {flags : Script.Flags}
  {lib : Library} {fee : Fees} {base F need spare : Nat} {coins : List Coin} {tx : Tx}
  {input : TxIn} {coin : Coin} {sc : Word} {dc feeC d checkFee : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length
    sig.length}

/-- The cache that the caller passes is one that `HeldWith` allows, for all inputs
and memories that keep the inputs `I` and their bytes. -/
theorem HeldWith.held (image : LoopImage p I m)
    (cache : sc ≠ 0 →
      Linked p I m (btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck) ∧
      Linked p I m (btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists) ∧
      Linked p I m (btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd) ∧
      ∀ K heap, (∀ x, I x → K x) → (∀ x, I x → heap x = m x) →
        SigCache.Finds p lib H dc feeC K heap sc ∧ SigCache.Adds p lib H dc feeC K heap sc)
    (K : Word → Prop) (heap : Memory) (keep : ∀ x, I x → K x ∧ heap x = m x) :
    HeldWith p lib H dc feeC K heap sc := by
  refine ⟨?_, (image.signing.code _ (by simp [OpCheckSig.texts])).steady keep⟩
  by_cases zero : sc = 0
  · exact .inl zero
  · obtain ⟨check, find, add, runs⟩ := cache zero
    have both := runs K heap (fun x i => (keep x i).1) fun x i => (keep x i).2
    exact .inr ⟨zero, check.steady keep, find.steady keep, add.steady keep, both.1, both.2⟩

/-- CheckSignature meets its contract for the caches that `HeldWith` allows, if the
ECDSA verifier gets the stack and the heap that the frames of the cache leave. -/
theorem HeldWith.checks (r : Loop.Runtime p lib H fee) (stack : fee.stack = 136 + dc + d)
    (price : fee.check = feeC + checkFee + feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (K : Word → Prop) (heap : Memory) (allowed : HeldWith p lib H dc feeC K heap sc)
    (needs : Ecdsa.Needs p lib H fee.stack fee.check K heap) :
    SigCache.Checks p lib H (120 + fee.stack) fee.check K heap
      (HeldWith p lib H dc feeC K heap) := by
  have lower : Ecdsa.Needs p lib H d checkFee K heap := { needs with verifies := verifies K heap }
  have held := SigCache.checks_held (dc := dc) (feeC := feeC) lower (r.signing K heap).copies
    allowed.2
  have depth : 120 + fee.stack = 256 + dc + d := by omega
  rw [depth, price]
  exact held.weaken fun _ c => c.1

/-- For every spend in which neither the P2SH rule nor the witness rule takes
part, NewEngine returns an engine, and Execute agrees with the full Script check.
The caller passes the signature cache `sc`. If it is not nil, then its code is
linked, and for all inputs and memories that keep the inputs and their bytes its
Exists finds only checks that pass and its Add returns, with `dc` bytes of stack
and at most `feeC` from the heap. The ECDSA verifier gets the stack and the
heap that the frames of the cache leave. -/
theorem EngineCaller.spendsHeld
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need)
    (rich : 10000 * F + 3 * H.charge 24 ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (some' : sig ≠ [] ∨ pk ≠ []) (bare : Bare flags pk (tx.inputWitness i))
    (stack : fee.stack = 136 + dc + d) (price : fee.check = feeC + checkFee + feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (cache : sc ≠ 0 →
      Linked p I m (btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck) ∧
      Linked p I m (btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists) ∧
      Linked p I m (btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd) ∧
      ∀ K heap, (∀ x, I x → K x) → (∀ x, I x → heap x = m x) →
        SigCache.Finds p lib H dc feeC K heap sc ∧ SigCache.Adds p lib H dc feeC K heap sc) :
    ∃ vm pair main alt s, Built false p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  h.spendsBy (C := HeldWith p lib H dc feeC) g rich ordered selected spent left right some' bare
    (HeldWith.held g.image cache) (HeldWith.checks g.runtime stack price verifies)

/-- For every P2SH spend with a push-only input script, NewEngine returns an engine,
and Execute agrees with the full Script check. Under the witness rule the witness
must be empty, and the last push must not be a witness program. The caller passes
the signature cache `sc`, with the same conditions as in `spendsHeld`. -/
theorem EngineCaller.redeemsHeld {c : Nat}
    (h : EngineCaller p live I respond H a (10000 * F + spare) m r f old fs ra (pk := pk) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (g : Supplies p lib H a fee I m tx.body base F need)
    (grows : PayToHash.Grows p lib H fee.stack) (image : PayToHash.Image p I m)
    (copy : ∀ n ≤ 1000, H.charge (24 * n) ≤ c)
    (rich : 543 * F + H.charge 96 + 6 * H.charge 24 + c ≤ spare)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (push : isPushOnly sig = true) (lock : isPayToScriptHash pk = true)
    (active : flags.p2sh = true)
    (plain : flags.witness = true → tx.inputWitness i = [] ∧
      witnessProgram? (FinalData.last sig).data = none ∧ RedeemStack p live respond m r f old fs)
    (stack : fee.stack = 136 + dc + d) (price : fee.check = feeC + checkFee + feeC)
    (verifies : ∀ K heap, Ecdsa.Verifies p lib H d checkFee K heap)
    (cache : sc ≠ 0 →
      Linked p I m (btcdAMD64SigCacheCheckBase, btcdAMD64SigCacheCheck) ∧
      Linked p I m (btcdAMD64SigCacheExistsBase, btcdAMD64SigCacheExists) ∧
      Linked p I m (btcdAMD64SigCacheAddBase, btcdAMD64SigCacheAdd) ∧
      ∀ K heap, (∀ x, I x → K x) → (∀ x, I x → heap x = m x) →
        SigCache.Finds p lib H dc feeC K heap sc ∧ SigCache.Adds p lib H dc feeC K heap sc) :
    ∃ vm pair main alt s, Built true p live respond old fs vm pair main alt r f m at_.script
        (word sig.length) at_.cap s ∧
      Served p lib (Judged old ra (scriptCheck flags coins i tx)) (invoke s ra) :=
  h.redeemsBy (C := HeldWith p lib H dc feeC) g grows image copy rich ordered selected spent left
    right push lock active plain (HeldWith.held g.image cache)
    (HeldWith.checks g.runtime stack price verifies)

end NewEngine

end BtcLean.Impl.ISA.X86
