import BtcLean.Impl.ISA.Core.CacheTableLoader
import BtcLean.Impl.ISA.X86.CacheInstalled
import BtcLean.Impl.ISA.X86.TapSpendLoaded

/-!
  # The table of the signature cache in the concrete memory on x86-64

  `CacheLoaded` puts the code of the cache into the memory of the caller. This
  module adds the table. The caller has no access to it. The functions of the
  cache have the caller's permissions and access to the table.

  Checked claims:
  * `tableHidden`: without the table the memory is the one of the caller.
  * `installed`: the code, the table and the address of the thread library's
    function are in place, whatever entries the table has.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheTableLoader (elsewhere fieldsPut layout place table)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CacheTables (Installed)
open Verify.SequencePool (InArena arenaSize arenaStart permissions)

variable {flags : Script.Flags} {f : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
  {input : TxIn} {coin : Coin} {seen : Option LoadedCache} {cells blank : Memory} {s : State}

/-- The permissions of the caller and access to the table. -/
def tablePermissions : Permissions where
  executable := permissions.executable
  readable x := permissions.readable x ∨ ¬ISA.Outside table.regions x
  writable x := permissions.writable x ∨ ¬ISA.Outside table.regions x
  protectedCode := by
    rintro x code (write | own)
    · exact permissions.protectedCode x code write
    · have range := place own
      have high : x.toNat < 0xc00000 := code.2
      omega

/-- The memory of the caller with the bytes `cells` of the table. -/
def withTable (cells : Memory) (s : State) : State :=
  { s with mem := hide table.regions cells s.mem }

/-- Without the table it is the memory of the caller. -/
theorem tableHidden : hidden table.regions s.mem (withTable cells s) = s := by
  have same : hide table.regions s.mem (hide table.regions cells s.mem) = s.mem := by
    funext x
    by_cases out : ISA.Outside table.regions x
    · rw [hide_changes x out, hide_changes x out]
    · rw [hide_inside out]
  exact congrArg (fun m => { s with mem := m }) same

/-- The caller has no access to the table. -/
theorem tableBlind : permissions.Blind table.regions where
  executable _ code := elsewhere (.inl (code.2.trans (by decide)))
  readable _ read := elsewhere (by
    rcases read with low | ⟨high, -⟩
    · exact .inl low
    · exact .inr high)
  writable _ write := elsewhere (by
    rcases write with ⟨-, low, -⟩ | ⟨-, low⟩ | ⟨high, -⟩
    · exact .inl (low.trans (by decide))
    · exact .inl low
    · exact .inr high)

/-- The cache may do what the caller may do. -/
theorem tableWithin : permissions.Within tablePermissions :=
  ⟨fun _ code => code, fun _ => .inl, fun _ => .inl⟩

/-- The code and the table of the cache are in place. -/
theorem installed (spent : LoadedInput coins i tx input coin) (fields : table.Fields cells) :
    Installed permissions tablePermissions table imports
      (withTable cells (loadedCaller seen flags f coins i tx input coin)).mem := by
  have got : 0x2a000 ≤ coreAMD64ThreadsGOT.toNat ∧ coreAMD64ThreadsGOT.toNat + 8 ≤ 0x1000000 := by
    decide
  have at_ (j : Nat) (lt : j < 8) :
      (coreAMD64ThreadsGOT + BitVec.ofNat 64 j).toNat = coreAMD64ThreadsGOT.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact {
    blind := tableBlind
    within := tableWithin
    linked := fun k => by
      obtain ⟨code, text⟩ : Mapped k.base k.code
          (loadedCaller seen flags f coins i tx input coin).mem ∧
            UserSpan permissions.executable k.base k.code.size := tableCode spent.small k
      have clear (j : Nat) (lt : j < k.code.size) := tableBlind.executable _ (text.2 j lt).2
      exact ⟨fun j lt => (hide_changes _ (clear j lt)).trans (code j lt), text⟩
    fields := fieldsPut fields
    layout := layout
    own := fun r mem => by
      have fit : ∀ r ∈ table.regions, r.1.toNat + r.2 ≤ 2 ^ 47 := by decide
      have room := fit r mem
      have own (j : Nat) (lt : j < r.2) : (r.1 + BitVec.ofNat 64 j).toNat < 2 ^ 47 ∧
          ¬ISA.Outside table.regions (r.1 + BitVec.ofNat 64 j) := by
        refine ⟨?_, fun out => absurd (hits_offset (by omega)) (not_lt.mpr (out r mem))⟩
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact ⟨⟨by omega, fun j lt => ⟨(own j lt).1, .inr (own j lt).2⟩⟩, by omega, fun j lt =>
        ⟨(own j lt).1, .inr (own j lt).2⟩⟩
    imports := by
      refine ⟨⟨by omega, fun j lt => ⟨by rw [at_ j lt]; omega, .inl (.inl ?_)⟩⟩,
        fun j lt write => ?_, (hide_read fun r mem j lt => ?_).trans (importedAt spent.small)⟩
      · rw [at_ j lt]
        omega
      · have value := at_ j lt
        rcases write with (write | write | write) | own
        · omega
        · omega
        · have := write.1
          simp only [arenaStart] at this
          omega
        · have := place own
          omega
      · refine elsewhere (.inl ?_) r mem
        rw [at_ j lt]
        omega }

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
