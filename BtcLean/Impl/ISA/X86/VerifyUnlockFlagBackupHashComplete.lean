import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPublish

/-!
  # Flagged P2PKH from VerifyScript to the published HASH160

  The same execution starts at VerifyScript, returns from the
  two scriptSig pushes, makes the conditional P2SH copy and
  runs the first two locking opcodes. Each modeled hash method
  receives its own arbitrary private scratch after its entry.

  Checked claims:
  * Both P2SH branches reach the completed OP_HASH160 with the original flag word.
  * The stack holds the signature, key and specification HASH160 of the key.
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

variable {input : TxIn} {coin : Coin} {left right : Script.Token}
  {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {call result ended : State}

/-- The completed three-item stack owns all of its payloads and
its full capacity outside the saved P2SH interval. -/
theorem Published.main (h : Published flags hash signature key ptr address s call result ended) :
    MainStack permissions reserved ended.mem sp (Core.SequencePool.headers 4) 4
      (hashItems ptr address (Core.SequencePool.payload 2) signature key) := by
  have earlier : Earlier live (hashItems ptr address (Core.SequencePool.payload 2) signature key) :=
    h.earlier.append (by simp) ((Hash160.hash160_length key).le.trans (by decide))
  have space : StackCopy.DataAllocation
      (withItems live (hashItems ptr address (Core.SequencePool.payload 2) signature key))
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
def ThroughHash (flags : Script.Flags) (m : Memory) (sig hash signature key : List UInt8)
    (next : Word → Word → State → State → State → State → Prop) : Prop :=
  ∃ ptr address s t u v back call,
    AtHash flags m sig hash signature key ptr address s t u v ∧
    Writer hash signature key ptr address v back call ∧
    ∀ first, ∃ out fin, AfterWrite key first call out ∧ Finalizing key call out fin ∧
      ∀ second, ∃ done ripemd, Finalized key second call fin done ∧
        RipemdAt key call done ripemd ∧
        RipemdLive hash signature key (Core.SequencePool.headers 4) ptr address
          (Core.SequencePool.payload 2) ripemd.mem ∧
        ∃ ready writer, RipemdReady key ripemd ready ∧ RipemdWriting key ripemd ready writer ∧
          ∀ third, ∃ written finish, RipemdWritten key third ripemd writer written ∧
            RipemdFinishing key ripemd written finish ∧
            ∀ fourth, ∃ result ended, RipemdFinished key fourth ripemd finish result ∧
              Digested flags hash signature key ptr address s call result ∧
              Published flags hash signature key ptr address s call result ended ∧
              next ptr address s call result ended

/-- For the exact spent P2PKH script and any two complete unlocking
pushes, execution publishes the digest of the second push while
preserving the caller's consensus flags and conditional saved pair. -/
theorem stackHash (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ThroughHash flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address _ _ _ ended =>
        MainStack permissions reserved ended.mem sp (Core.SequencePool.headers 4) 4
          (hashItems ptr address (Core.SequencePool.payload 2) left.data right.data) := by
  obtain ⟨ptr, address, s, t, u, v, path⟩ := enterHash m empty flags seq pk size
  have loaded := path
  rw [pk] at loaded
  have bound := (seq.bounds right (by simp)).2
  obtain ⟨back, call, writer⟩ := path.write (loaded.images size) size bound
  refine ⟨ptr, address, s, t, u, v, back, call, path, writer, fun first => ?_⟩
  obtain ⟨out, written⟩ := writer.returned first
  obtain ⟨fin, final⟩ := writer.finalizing written
  refine ⟨out, fin, written, final, fun second => ?_⟩
  obtain ⟨done, sha⟩ := final.returned second
  obtain ⟨ripemd, entered⟩ := writer.ripemdAt sha
  have liveAt := writer.live size entered.effects
  obtain ⟨ready, init⟩ := entered.construct liveAt.constants
  obtain ⟨callAt, writing⟩ := init.write liveAt
  refine ⟨done, ripemd, sha, entered, liveAt, ready, callAt, init, writing, fun third => ?_⟩
  obtain ⟨written, response⟩ := writing.returned third
  obtain ⟨finish, last⟩ := response.finalizing writing liveAt
  refine ⟨written, finish, response, last, fun fourth => ?_⟩
  obtain ⟨result, returned⟩ := last.returned fourth
  have digest := path.digested size writer entered returned
  obtain ⟨ended, published⟩ := digest.publish size bound
  exact ⟨result, ended, returned, digest, published, published.main⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
