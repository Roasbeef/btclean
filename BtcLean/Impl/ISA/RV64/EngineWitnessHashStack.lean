import BtcLean.Impl.ISA.RV64.EngineWitnessHashUpdate

/-!
  # The RV64 main stack after HASH160

  Checked claims:
  * The original signature and public key remain in their slots.
  * The new top is a twenty-byte slice of the allocated object,
    with exactly the digest of the second unlocking item.
  * Saved links, engine index and the two charged operations survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {base : Word} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c : State}


/-- The main stack and the live reads after replacing the duplicate
public-key header with the HASH160 result. -/
structure PublishedStack (m heap : Memory) (sig : List UInt8) (signature key : Script.Token) :
    Prop where
  /-- Protected data outside the original caller frame survives. -/
  kept : Core.Heap.Preserved live old 296 m heap
  /-- The handler, dispatch and saved receiver words survive. -/
  links : HashLinks heap
  /-- DUP and HASH160 are the two charged operations. -/
  charge : readLE heap (window 0 + 376) 8 = 2
  /-- The locking script remains selected. -/
  index : readLE heap (window 0 + 160) 8 = 1
  /-- The main stack contains three entries. -/
  head : SliceAt heap (window 0 + 288) (window 2) 3 1003
  /-- The original signature retains its slot and bytes. -/
  first : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature heap
  /-- The original key retains its slot and bytes. -/
  second : PushItem permissions live m old (window 2) 0xc000 1
    signature.byteSize sig.length key heap
  /-- The top slice covers precisely the twenty-byte allocation. -/
  top : SliceAt heap (StackPush.slot (window 2) 2) (window 4) 20 20
  /-- Its bytes equal HASH160 of the original key. -/
  digest : ∀ j (hj : j < (Hash160.hash160 key.data).length),
    heap (window 4 + word j) = (Hash160.hash160 key.data)[j].toBitVec

/-- The actual handler update establishes all three slot descriptions
from the views just after the linked Hash160 return. -/
theorem HashUpdate.stack (change : HashUpdate b.mem heap)
    (before : AfterHash m sig signature key a b) :
    PublishedStack m heap sig signature key := by
  have kept : Core.Heap.Preserved live old 296 m heap := fun a n held gap =>
    (change.kept a n held gap).trans (before.data.kept a n held gap)
  obtain ⟨head, top⟩ := change.fields before
  refine ⟨kept, ?_, ?_, ?_, head,
    before.data.first.keep change.slots (by decide) kept,
    before.data.second.keep change.slots (by decide) kept, top, change.digest before⟩
  · refine ⟨Eq.trans ?_ before.links.1, Eq.trans ?_ before.links.2.1,
      Eq.trans ?_ before.links.2.2⟩
    all_goals apply change.keep
    all_goals exact separate (by decide) (by decide) (by decide)
  · refine Eq.trans ?_ before.data.charge
    apply change.keep
    all_goals exact separate (by decide) (by decide) (by decide)
  refine Eq.trans ?_ before.data.index
  apply change.keep
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
