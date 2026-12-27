import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.Connect.TxFit
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Scripts.InitSite
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Script.Sighash.Taproot
import BtcLean.Script.Sighash.WitnessV0

/-!
# The contract of `PrecomputedTransactionData::Init<CTransaction>`

`CheckInputScripts` calls `Init` before it checks the first script. The function moves the vector
of spent outputs into the data object. Then it computes the hashes that the signature hashes of the
inputs need. It computes the BIP143 hashes if an input has a witness and spends a script that is
not a version 1 witness program of 32 bytes. It computes the BIP341 hashes if an input has a
witness and spends such a program. It does not use the allocator.

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script.Sighash
open BtcLean.Script.Sighash.Taproot
open BtcLean.Serialize
open ShaReply (argument)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)}

/-- The BIP143 part of the data object at `d` is ready. -/
def SegwitHashes (d : Word) (body : TxBody) (m : Memory) : Prop :=
  readLE m (d + 257#64) 1 = 1#64 ∧
    argument m (d + 161#64) 32#64 =
        Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) ∧
      argument m (d + 193#64) 32#64 =
          Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) ∧
        argument m (d + 225#64) 32#64 = Sha256.sha256d (encodeElems body.outputs.val)

/-- The BIP341 part of the data object at `d` is ready. The transaction spends `spent`. -/
def TaprootHashes (d : Word) (body : TxBody) (spent : List TxOut) (m : Memory) : Prop :=
  readLE m (d + 160#64) 1 = 1#64 ∧ argument m d 32#64 = shaPrevouts (inputCommitments body) ∧
    argument m (d + 32#64) 32#64 = shaSequences (inputCommitments body) ∧
      argument m (d + 64#64) 32#64 = shaOutputs body.outputs.val ∧
        argument m (d + 96#64) 32#64 = shaAmounts spent ∧
          argument m (d + 128#64) 32#64 = shaScriptPubKeys spent

/-- The script of a version 1 witness program of 32 bytes: 34 bytes that start with `OP_1`. -/
def TaprootShape (code : List UInt8) : Prop :=
  code.length = 34 ∧ code.head? = some 0x51

/-- An input has a witness, and the script that it spends has not the taproot shape. -/
def UsesSegwit (tx : Tx) (coins : List Coin) : Prop :=
  ∃ j, ∃ lt : j < coins.length,
    tx.inputWitness j ≠ [] ∧ ¬TaprootShape coins[j].output.scriptPubKey.code.val

/-- An input has a witness, and the script that it spends has the taproot shape. -/
def UsesTaproot (tx : Tx) (coins : List Coin) : Prop :=
  ∃ j, ∃ lt : j < coins.length,
    tx.inputWitness j ≠ [] ∧ TaprootShape coins[j].output.scriptPubKey.code.val

/-- The linked address of `PrecomputedTransactionData::Init<CTransaction>`. -/
def coreRV64InitDataBase : Word := 0x64f5e6#64

/-- The parts of the memory that `Init` changes: its stack, the data object and the header of the
vector that it moves. -/
abbrev initRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 65536#64, 65536), (r 10, 296), (r 12, 24)]

/-- From the memory `m₀` on, the machine code of `Init` moves the vector of spent outputs into the
data object and computes the hashes. -/
def PreparesData (lib : Library) (H : Heap (Data p)) (m₀ : Memory) : Prop :=
  ∀ {r cell tx coins b outs m}, Frozen p m₀ m →
    InitSite p lib H r cell tx coins b outs m →
      Leads p lib ⟨coreRV64InitDataBase, r, m⟩
        (Handed H ⟨coreRV64InitDataBase, r, m⟩ (initRanges r) fun _ heap =>
          Changes (initRanges r) m heap ∧
            readLE heap (r 10 + 264#64) 8 = b ∧
            readLE heap (r 10 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            readLE heap (r 10 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            readLE heap (r 10 + 288#64) 1 = 1#64 ∧
            Zeros heap (r 12) 24 ∧
            (UsesSegwit tx coins → SegwitHashes (r 10) tx.body heap) ∧
            (UsesTaproot tx coins →
              TaprootHashes (r 10) tx.body (coins.map (·.output)) heap))

end BtcLean.Impl.ISA.RV64.Chain
