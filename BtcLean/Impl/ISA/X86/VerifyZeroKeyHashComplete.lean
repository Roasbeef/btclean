import BtcLean.Impl.ISA.X86.VerifyZeroKeyPublish

/-!
  # P2PKH with the empty key from VerifyScript to the published HASH160

  The same execution starts at VerifyScript, returns from the
  signature and empty-key pushes, makes the conditional P2SH copy
  and runs the first two locking opcodes. Each modeled hash method
  receives its own arbitrary private scratch after its entry.

  Checked claims:
  * Both P2SH branches reach the completed OP_HASH160 with the original flag word.
  * The stack holds the empty key, key and specification HASH160 of the key.
  * The active items are disjoint from the entire saved region.
  * The 20-byte push, OP_EQUALVERIFY and OP_CHECKSIG remain unread.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (withItems)
open Core.SequencePool (Earlier)

variable {input : TxIn} {coin : Coin} {left token : Script.Token}
  {flags : Script.Flags} {hash signature : List UInt8} {address : Word}
  {call result ended : State}

/-- The completed stack holds the signature, empty key and hash in a
four-slot array outside the saved P2SH interval. -/
theorem ZeroKeyPublished.main (h : ZeroKeyPublished flags hash signature s call result ended) :
    ItemStack permissions reserved ended.mem sp (Core.SequencePool.headers 4) 4
      (hashItems (signatureSlot signature) 0 (Core.SequencePool.payload 2) signature []) := by
  have earlier : Earlier live (hashItems (signatureSlot signature) 0 (Core.SequencePool.payload 2)
      signature []) :=
    h.earlier.append (by simp) ((Hash160.hash160_length []).le.trans (by decide))
  have space : StackCopy.DataAllocation
      (withItems live (hashItems (signatureSlot signature) 0 (Core.SequencePool.payload 2) signature
          []))
      permissions vector 4096 := by
    apply Core.SequencePool.space access (by decide) (by decide) (by decide)
    intro x lo _ hx
    have less : x.toNat < 0x4000000 + 1024 * 3 := earlier x hx
    exact (not_le.mpr (lt_of_lt_of_le less (by decide))) lo
  refine ⟨h.stack.nonempty, h.stack.fits, h.stack.header, h.stack.storage.1,
    h.stack.storage.2.1.extended space, ?_⟩
  rw [reserved, StackItems.withItems_region]
  exact StackItems.extendFresh h.stack.storage.2.2 (separate (by decide) (by decide) (by decide))

/-- A single two-script execution reaches the hash publication.
The continuation uses the same original locking call, the SHA
writer entry, the digest return and the completed opcode state. -/
def ZeroKeyThroughHash (flags : Script.Flags) (m : Memory) (sig hash signature : List UInt8)
    (next : State → State → State → State → Prop) : Prop :=
  ∃ s t u v back call,
    ZeroKeyAtHash flags m sig hash signature s t u v ∧
    ZeroKeyWriter hash signature v back call ∧
    ∀ first, ∃ out fin, AfterWrite [] first call out ∧ Finalizing [] call out fin ∧
      ∀ second, ∃ done ripemd, Finalized [] second call fin done ∧
        RipemdAt [] call done ripemd ∧
        ZeroKeyLive hash signature (Core.SequencePool.headers 4) ripemd.mem ∧
        ∃ ready writer, RipemdReady [] ripemd ready ∧ RipemdWriting [] ripemd ready writer ∧
          ∀ third, ∃ written finish, RipemdWritten [] third ripemd writer written ∧
            RipemdFinishing [] ripemd written finish ∧
            ∀ fourth, ∃ result ended, RipemdFinished [] fourth ripemd finish result ∧
              ZeroKeyDigested flags hash signature s call result ∧
              ZeroKeyPublished flags hash signature s call result ended ∧
              next s call result ended

/-- For the exact spent P2PKH script, a signature push and an empty key,
execution publishes the digest of the second push while preserving the
caller's consensus flags and conditional saved pair. -/
theorem stackHashZeroKey (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ZeroKeyThroughHash flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun _ _ _ ended =>
        ItemStack permissions reserved ended.mem sp (Core.SequencePool.headers 4) 4
          (hashItems (signatureSlot token.data) 0 (Core.SequencePool.payload 2) token.data []) := by
  obtain ⟨s, t, u, v, path⟩ := enterZeroKeyHash m empty flags seq pk size
  have loaded := path
  rw [pk] at loaded
  obtain ⟨back, call, writer⟩ := path.write (loaded.images size) size
  refine ⟨s, t, u, v, back, call, path, writer, fun first => ?_⟩
  obtain ⟨out, written⟩ := writer.returned first
  obtain ⟨fin, final⟩ := writer.finalizing written
  refine ⟨out, fin, written, final, fun second => ?_⟩
  obtain ⟨done, sha⟩ := final.returned second
  obtain ⟨ripemd, entered⟩ := writer.ripemdAt sha
  have liveAt := writer.live size entered.effects
  obtain ⟨ready, init⟩ := entered.construct liveAt.constants
  obtain ⟨callAt, writing⟩ := writeZeroKeyDigest init liveAt
  refine ⟨done, ripemd, sha, entered, liveAt, ready, callAt, init, writing, fun third => ?_⟩
  obtain ⟨written, response⟩ := writing.returned third
  obtain ⟨finish, last⟩ := finishZeroKeyDigest response writing liveAt
  refine ⟨written, finish, response, last, fun fourth => ?_⟩
  obtain ⟨result, returned⟩ := last.returned fourth
  have digest := path.digested size writer entered returned
  obtain ⟨ended, published⟩ := digest.publish size
  exact ⟨result, ended, returned, digest, published, published.main⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
