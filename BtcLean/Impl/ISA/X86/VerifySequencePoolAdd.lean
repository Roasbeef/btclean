import BtcLean.Impl.ISA.X86.VerifySequencePoolFirst

/-!
  # Allocation at the x86-64 depth split

  The full-array call reserves the doubled capacity before the new
  payload. The in-place call skips the array allocation. In both
  cases the resolved copy import survives through the caller frame.

  Checked claims:
  * A separate one-slot stack can grow under a new reader.
  * Growth always has a fresh doubled array and a separate data slot.
  * The spare branch excludes both allocator spill words from the slot.
  * The interpreter's runtime contract holds for the selected branch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {keep : Word → Prop} {m out : Memory}
  {buf ptr array link stack base : Word} {n d cap count : Nat} {items : Items}

open VerifyPairExample (resumed)
open StackCopy (beforeMove)

private theorem insertingLive {x : Word} (h : live x) :
    inserting live buf cap items x := .inl (.inl h)

/-- A reached vector-growth call has array, payload, copy and
release services when the earlier items and temporary are live. -/
theorem fullAt (state : Supply s.mem items.length)
    (earlier : Earlier live items) (depth : items.length ≤ 1000)
    (small : cap ≤ 520) (size : n ≤ 520) :
    let keep := inserting live (reader cap) cap items
    let old := headers items.length
    StackCopy.GrowthRuntime permissions (beforeMove keep old items.length) respond 0 move
        (low + 16) items.length n s ∧
      StackCopy.GrowRelease permissions keep respond coreAMD64StackCopyBase move (low + 16)
        old (reader cap) items.length n s := by
  have fresh := earlier.arrayFresh access depth small
    (d := items.length) (count := 2 * items.length) (by omega) le_rfl
  have twice : 48 * items.length = 24 * (2 * items.length) := by omega
  have reserved := ((earlier.reserve small).array (count := items.length) (by omega)).array
    (count := 2 * items.length) (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, arrayRelease _ _⟩
  · rw [twice]
    intro request _ pc _ _ top _ ret arg
    exact ⟨_, headerAt pc top ret arg (by omega), resumed _ _ _, fresh⟩
  · intro fresh mid alloc _
    rw [twice] at alloc ⊢
    obtain ⟨rfl, next⟩ := state.headers (by omega) alloc
    intro request path pc _ _ top _ ret _
    exact (next.path path).payloadCall reserved depth size pc top ret (.inl rfl)
  intro _
  refine ⟨state.2, ?_, separate (by decide) (by decide +kernel) (by decide +kernel),
    ?_, separate (by decide) (by decide) (by decide), fun _ _ => library _⟩
  · exact (held (by decide +kernel)).mono fun _ h => .inl (insertingLive h)
  exact (held (by decide)).mono fun _ h => .inl (insertingLive h)

private theorem full (ready : Supply s.mem items.length)
    (earlier : Earlier live items) (depth : items.length ≤ 1000)
    (small : cap ≤ 520) (size : n ≤ 520) :
    FullRuntime permissions (inserting live (reader cap) cap items) respond
      0 move sp low 0x6000 stack (headers items.length) (reader cap) items.length n s := by
  intro call trace _
  exact fullAt (ready.path trace) earlier depth small size

/-- A one-slot stack inherited from scriptSig grows to two slots.
The old reader is gone. The current reader is sized for precisely
the locking payload, independently of the unlocking payload. -/
theorem secondPush {bytes : List UInt8} (ready : Supply s.mem 1)
    (first : bytes.length ≤ 520) (size : n ≤ 520) :
    FullRuntime permissions (inserting live (reader n) n [(payload 0, bytes)]) respond
      0 move sp low 0x6000 stack (headers 1) (reader n) 1 n s :=
  full ready (lower.empty.append (by decide) first) (by simp) size size

private theorem spareSpace (earlier : Earlier live items) (small : cap ≤ 520)
    (bound : count ≤ 2000) :
    Reserved items.length
      (spareLive (spareKept (inserting live (reader cap) cap items) sp) (headers count) count) := by
  have safe := (earlier.reserve small).array bound
  rintro x (prior | slots)
  · exact safe x (.inl prior.1)
  exact safe x (.inr slots)

private theorem kept {a : Word}
    (fit : a.toNat + n ≤ 0x4000000) (away : DisjointRead (sp - 24) 16 a n) :
    Span (spareKept (inserting live buf cap items) sp) a n :=
  ⟨(held fit).1, fun i hi => ⟨insertingLive ((held fit).2 i hi), away i hi⟩⟩

/-- The same concrete allocator serves an in-place insertion with the
active reader, earlier payloads and entire header array still live. -/
theorem inplace (ready : Supply s.mem items.length)
    (earlier : Earlier live items) (depth : items.length ≤ 1000)
    (small : cap ≤ 520) (size : n ≤ 520) (bound : count ≤ 2000) :
    SpillRuntime permissions (inserting live (reader cap) cap items) respond
      0 move sp (headers count) count n s := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro request path pc _ _ top _ ret _
    exact (ready.path path).payloadCall (spareSpace earlier small bound)
      depth size pc top ret (.inr rfl)
  · intro _
    refine ⟨ready.2, ?_, ?_, separate (by decide) (by decide) (by decide), library _⟩
    · exact kept (by decide +kernel) (separate (by decide) (by decide +kernel) (by decide +kernel))
    exact kept (by decide) (separate (by decide) (by decide) (by decide))
  intro ptr mid via
  obtain ⟨rfl, _⟩ := ready.payload depth (.inr rfl) via
  have addr := payload_nat depth
  apply separate (by decide) (by omega)
  left
  exact le_trans (by decide : (sp - 24).toNat + 16 ≤ 0x4000000) (by omega)

/-- After a reached reader, the marked layout supplies the selected
growth or spare-capacity runtime without predicting any verdict. -/
theorem Layout.insert {h : Mark} (layout : Layout h) (depth : h.items.length ≤ 1000)
    (size : n ≤ 520) (ready : Supply s.mem h.items.length) (small : cap ≤ 520) :
    AddRuntime permissions (inserting live (reader cap) cap h.items) respond 0 move sp low
      0x6000 stack h.array (reader cap) h.items.length h.count n s := by
  rw [layout.slots]
  unfold AddRuntime
  split
  · rename_i eq
    rw [← eq]
    exact full ready layout.earlier depth small size
  exact inplace ready layout.earlier depth small size layout.bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool
