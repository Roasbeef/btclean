import BtcLean.Impl.ISA.X86.VerifyUnlockShortParsed

/-!
  # Every x86-64 parser reply on the short-form path

  The signature at the first DER entry remains the original item.
  The later compact parser sees the two right-aligned fields. Each
  service admits at least one reply.

  Checked claims:
  * Every admissible service response reaches the parser return
    with the installed objects.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {i x z : Nat} {deep : Bool}
  {y k b e w q s t u out : State} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {coin : Coin} {ptr address array : Word} {method : UInt8}
  {v first entry choice : State} {epilogue : Option State}

/-- After the returned legacy hash, the checked verifier parses both
short-form fields and recovers the actual key and scalar representations. -/
theorem LegacyHashReturn.parseShort
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) (parsed : Spend.keyParses key = true)
    (pair : ShortPair signature.dropLast left right x z)
    (copyA : CopiesSlot true left) (copyB : CopiesSlot false right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (rep : Faithful encode sig) :
    ∃ k, PairChecked encode sig signature key (compactField left) (compactField right) y k := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨k, call⟩ := h.publicParser size shape
  refine ⟨k, call, call.request.reply encode, ?_⟩
  intro b pub
  obtain ⟨e, entry⟩ := h.enterDer size bound parsed call pub
  obtain ⟨w, init⟩ := entry.compact h.memory.source size
  refine ⟨e, w, entry, init, init.request.reply, ?_⟩
  intro q cleared
  obtain ⟨s, called⟩ := init.shortPair entry h.memory.source size pair copyA copyB cleared
  refine ⟨init.request.initial rep cleared, s, called, called.request.reply sig, ?_⟩
  intro u compact
  obtain ⟨out, ok⟩ := called.shortSuccess entry h.memory.source size pair lo hi compact
  refine ⟨out, ok, ?_⟩
  rw [ok.publicKey]
  exact call.keyObject parsed pub

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
