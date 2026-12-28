import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData
import BtcLean.Impl.ISA.X86.Chain.Scripts.InitSite

/-!
  # The contract of `PrecomputedTransactionData::Init<CTransaction>` on x86-64

  `CheckInputScripts` calls `Init` before it checks the first script. The
  function moves the vector of spent outputs into the data object. Then it
  computes the hashes that the signature hashes of the inputs need. It computes
  the BIP143 hashes if an input has a witness and spends a script that is not a
  version 1 witness program of 32 bytes. It computes the BIP341 hashes if an
  input has a witness and spends such a program. It does not use the allocator.

  The predicates for the hashes are the ones of the RV64 contract.

  Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (SegwitHashes TaprootHashes UsesSegwit UsesTaproot)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions}

/-- The parts of the memory that `Init` changes: its stack, the data object and
the header of the vector that it moves. -/
abbrev initRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 - 65536#64, 65536), (r 7, 296), (r 2, 24)]

/-- From the memory `m₀` on, the machine code of `Init` moves the vector of
spent outputs into the data object and computes the hashes. -/
def PreparesData (lib : Library) (H : Heap (UserData p)) (m₀ : Memory) : Prop :=
  ∀ {r f fs tx coins b outs m}, Frozen (user p) m₀ m →
    InitSite p lib H fs r tx coins b outs m →
      Leads p lib ⟨coreAMD64InitDataBase, r, f, m, fs⟩
        (Handed H ⟨coreAMD64InitDataBase, r, f, m, fs⟩ (initRanges r) fun _ heap =>
          Changes (initRanges r) m heap ∧
            readLE heap (r 7 + 264#64) 8 = b ∧
            readLE heap (r 7 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            readLE heap (r 7 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            readLE heap (r 7 + 288#64) 1 = 1#64 ∧
            Zeros heap (r 2) 24 ∧
            (UsesSegwit tx coins → SegwitHashes (r 7) tx.body heap) ∧
            (UsesTaproot tx coins →
              TaprootHashes (r 7) tx.body (coins.map (·.output)) heap))

end BtcLean.Impl.ISA.X86.Chain
