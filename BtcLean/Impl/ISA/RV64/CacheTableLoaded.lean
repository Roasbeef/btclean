import BtcLean.Impl.ISA.Core.CacheTableLoader
import BtcLean.Impl.ISA.RV64.CacheInstalled
import BtcLean.Impl.ISA.RV64.CoreTaprootLoaded

/-!
  # The table of the signature cache in the concrete memory on RV64

  `CoreCacheLoaded` puts the code of the cache into the memory of the caller.
  This module adds the table. The caller has no access to it. The functions of
  the cache have the caller's permissions and access to the table.

  Checked claims:
  * `tableHidden`: without the table the memory is the one of the caller.
  * `installed`: the code, the table and the addresses of the lock functions
    are in place, whatever entries the table has.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheTableLoader (table)
open BtcLean.Impl.ISA.Core.WitnessLoader (LoadedInput)
open CacheTables (Installed)

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin} {seen : Option LoadedCache} {cells blank : Memory} {s : State}

/-- The permissions of the caller and access to the table. -/
def tablePermissions : Permissions where
  executable := permissions.executable
  readable x := permissions.readable x ∨ ¬ISA.Outside table.regions x
  writable x := permissions.writable x ∨ ¬ISA.Outside table.regions x
  protectedCode := by
    rintro x code (write | own)
    · exact permissions.protectedCode x code write
    · have place := Core.CacheTableLoader.place own
      have high : x.toNat < 0x1000000 := code.2.1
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
  executable _ code := Core.CacheTableLoader.elsewhere (.inl (code.2.1.trans (by decide)))
  readable _ read := Core.CacheTableLoader.elsewhere (by
    rcases read with low | ⟨-, low⟩ | ⟨high, -⟩ <;> omega)
  writable _ write := Core.CacheTableLoader.elsewhere (by
    rcases write with ⟨-, low⟩ | ⟨high, -⟩ <;> omega)

/-- The cache may do what the caller may do. -/
theorem tableWithin : permissions.Within tablePermissions :=
  ⟨fun _ code => code, fun _ => .inl, fun _ => .inl⟩

/-- The code and the table of the cache are in place. -/
theorem installed (spent : LoadedInput coins i tx input coin) (fields : table.Fields cells) :
    Installed permissions tablePermissions table imports
      (withTable cells (loadedCaller seen flags coins i tx input coin)).mem := by
  have low (a : Btcd.RiscV.Word) (n : Nat) (fit : a.toNat + n ≤ 0x1000000) :
      Clear table.regions a n := by
    intro r mem j lt
    refine Core.CacheTableLoader.elsewhere (.inl ?_) r mem
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have places : ∀ w ∈ [(EvalImages.coreRV64ReadLockGOT, imports.read),
      (EvalImages.coreRV64WriteLockGOT, imports.write),
      (EvalImages.coreRV64UnlockGOT, imports.unlock),
      (EvalImages.coreRV64ThreadsGOT, imports.threads)],
      0x282d4 ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ 0x1000000 := by decide
  exact {
    blind := tableBlind
    within := tableWithin
    linked := fun k => by
      obtain ⟨code, even, text⟩ : Mapped k.base k.code
          (loadedCaller seen flags coins i tx input coin).mem ∧
            TextAccess permissions k.base k.code.size := tableCode spent.small k
      have clear (j : Nat) (lt : j < k.code.size) := tableBlind.executable _ (text.2 j lt)
      exact ⟨fun j lt => (hide_changes _ (clear j lt)).trans (code j lt), even, text⟩
    fields := Core.CacheTableLoader.fieldsPut fields
    layout := Core.CacheTableLoader.layout
    own := fun r mem => by
      have fit : ∀ r ∈ table.regions, r.1.toNat + r.2 ≤ 2 ^ 64 := by decide
      have own (j : Nat) (lt : j < r.2) : ¬ISA.Outside table.regions (r.1 + BitVec.ofNat 64 j) :=
        fun out => absurd (hits_offset (by have := fit r mem; omega)) (not_lt.mpr (out r mem))
      exact ⟨⟨fit r mem, fun j lt => .inr (own j lt)⟩, fit r mem, fun j lt => .inr (own j lt)⟩
    imports := fun w mem => by
      have place := places w mem
      refine ⟨⟨by omega, fun j lt => .inl (.inl ?_)⟩, fun j lt write => ?_,
        (hide_read (low w.1 8 place.2)).trans (importedAt spent.small w mem)⟩
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · have at_ : (w.1 + BitVec.ofNat 64 j).toNat = w.1.toNat + j := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rcases write with (write | write) | own
        · omega
        · omega
        · have := Core.CacheTableLoader.place own
          omega
    even := by decide }

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
