import BtcLean.Impl.ISA.RV64.EngineWitnessShaCall

/-!
  # The live data surrounding the RV64 hash frame

  Checked claims:
  * The reached hash call identifies both occupied data slots.
  * Changes confined to the handler's frame leave the engine
    header, both slots and all original input bytes intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {t u : State}


open BtcLean.Impl.ISA.Scan (Framed)

variable {heap next : Memory}

/-- Live machine data and code shared by the hash calls. -/
structure HashLive (m heap : Memory) (sig : List UInt8) (signature key : Script.Token) : Prop where
  /-- The checked caller retains the original protected reads. -/
  kept : Core.Heap.Preserved live old 296 m heap
  /-- The caller's Hash160 code is installed. -/
  caller : Loaded live old heap btcdRV64Hash160Base btcdRV64Hash160
    (TextAccess permissions btcdRV64Hash160Base btcdRV64Hash160.size)
  /-- Both DUP and HASH160 were charged. -/
  charge : readLE heap (window 0 + 376) 8 = 2
  /-- The engine is executing the locking script. -/
  index : readLE heap (window 0 + 160) 8 = 1
  /-- The main stack still holds two items. -/
  head : SliceAt heap (window 0 + 288) (window 2) 2 1003
  /-- The lower item points to the original signature bytes. -/
  first : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature heap
  /-- The upper item points to the original key bytes. -/
  second : PushItem permissions live m old (window 2) 0xc000 1
    signature.byteSize sig.length key heap
  /-- The allocated result still awaits the client copy. -/
  clear : ∀ j : Nat, j < 20 → heap (window 4 + word j) = 0

/-- The selected Hash160 call provides all the retained values. -/
theorem HashAt.views (run : HashAt m i sig h signature key t) :
    HashLive m t.mem sig signature key := by
  obtain ⟨_, kept, caller, _, clear, charge, index, head, first, second, _⟩ := run
  exact ⟨kept, caller, charge, index, head, first, second, clear⟩

/-- Spills and output stores in the nested frame preserve the engine,
code, original items, script data and heap result. -/
theorem HashLive.after (data : HashLive m heap sig signature key)
    (writes : Framed heap next (hashBase old) 296) :
    HashLive m next sig signature key := by
  have step : Core.Heap.Preserved live old 296 heap next :=
    fun _ _ held gap => writes _ _ (outside (by decide) (by decide) held gap)
  have kept : Core.Heap.Preserved live old 296 m next :=
    fun a n held gap => (step a n held gap).trans (data.kept a n held gap)
  have slots : PriorSlots (window 2) 2 heap next := by
    have cover : DisjointRead (hashBase old) 296 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    intro j hj off fit
    exact writes _ _ (by simpa [StackPush.slot, word] using
      (cover.field (24 * j) 24 (by omega)).field off.toNat 8 fit)
  have engine (off : Nat) (fit : off + 8 ≤ 440) := writes _ _ (separateHash.field off 8 fit)
  have digest : DisjointRead (hashBase old) 296 (window 4) 20 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨kept, data.caller.after step, (engine 376 (by decide)).trans data.charge,
    (engine 160 (by decide)).trans data.index,
    ⟨(engine 288 (by decide)).trans data.head.1, (engine 296 (by decide)).trans data.head.2.1,
      (engine 304 (by decide)).trans data.head.2.2⟩,
    data.first.keep slots (by decide) kept, data.second.keep slots (by decide) kept,
    fun j hj => (writes.byte digest hj).trans (data.clear j hj)⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
