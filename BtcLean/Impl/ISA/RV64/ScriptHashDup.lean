import BtcLean.Impl.ISA.RV64.ExecuteDupStep
import BtcLean.Impl.ISA.RV64.ScriptHashAdvance

/-!
  # OP_DUP in the opcode loop on RV64, with the Go heap

  Checked claims:
  * From Step, OP_DUP comes back to the loop with the top item twice.
  * The premises of the loop hold again.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word payloadBase sliceBase sliceCapacity)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I live : Word → Prop} {m heap : Memory}
  {old g vm pair main ra data cap index value vcap : Word} {bytes item : List UInt8} {step : State}
  {depth pos d ordinal count : Nat}

/-- Any slice is the payload of a push in a script that starts one byte
before it. -/
    theorem sliceItem (elem : SliceAt heap (StackPush.slot main d) value (word item.length) vcap)
        (contents : ∀ i (hi : i < item.length), heap (value + word i) = item[i].toBitVec)
    (view : PayloadView p live m old value item) :
    PushItem p live m old main (value - word 1) d 0 (vcap.toNat + 1) ⟨0x14, item⟩ heap := by
  have base : sliceBase (value - word 1) 0 (vcap.toNat + 1) 0x14 = value := by
    rw [sliceBase, ite_eq_right (by decide), payloadBase]
    have : Script.Token.lengthFieldSize 0x14 = 0 := by decide
    rw [this]
    simp [word]
  have capacity : sliceCapacity 0 (vcap.toNat + 1) 0x14 = vcap := by
    rw [sliceCapacity, ite_eq_right (by decide)]
    have : Script.Token.lengthFieldSize 0x14 = 0 := by decide
    rw [this]
    simp [word]
  unfold PushItem
  dsimp only
  rw [base, capacity]
  exact ⟨elem, contents, fun _ => view⟩

/-- OP_DUP copies the top item. -/
theorem dupStep (w : World p H I m old g vm pair main depth)
    (script : ParseInput p I m old g data cap bytes)
    (helper : Linked p I m (btcdRV64DupNBase, btcdRV64DupN))
    (barrier : Span I btcdRV64Barrier 4) (apart : DisjointRead main (24 * 1003) vm 440)
    (ready : PushReady (Wide H I old) m old vm main ra g data index bytes pos
      cap.toNat (d + 1) ordinal count step)
    (valid : ScriptIndex index) (bound : d + 1 ≤ 1000) (limit : count < 201)
    (small : bytes.length ≤ 10000) (inside : pos < bytes.length) (byte : bytes[pos] = 118)
    (elem : SliceAt step.mem (StackPush.slot main d) value (word item.length) vcap)
    (input : Span I value item.length ∧ Span p.readable value item.length)
    (contents : ∀ i (hi : i < item.length), m (value + word i) = item[i].toBitVec)
    (fits : item.length ≤ vcap.toNat ∧ vcap.toNat < 2 ^ 63) :
    CheckedArrives p step (fun u =>
      Advanced p H I m step.mem old g vm pair main ra data index bytes depth (pos + 1) cap.toNat
        (d + 2) ordinal (count + 1) 0 (d + 1) u ∧
      SliceAt u.mem (StackPush.slot main (d + 1)) value (word item.length) vcap) := by
  have env := w.wide script
  have script1 : ParseInput p (Wide H I old) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => Wide.input
  have held := w.frame.held
  have floor := held.deep
  have room := w.deep
  have top := w.frame.bound
  dsimp only at floor top
  have oldBase : old = base old + word 96 := by
    have := child_top old
    simp only [base, word]
    bv_omega
  have lowBase : dupBase (dispatchBase old) = base old - word 312 := by
    rw [dupBase, dispatch_below]
    grind
  have low {b : Word} {k : Nat} (span : Span (StackArea.Off ⟨base old, depth, 392⟩) b k) :
      DisjointRead (dupBase (dispatchBase old)) 156 b k := by
    rw [lowBase]
    have := belowFrame (deep := 312) (size := 156) held span (by dsimp only; omega)
      (by dsimp only; omega)
    exact this
  have outside {b : Word} {k : Nat} (span : Span I b k) : DisjointRead old 296 b k := by
    rw [oldBase]
    exact held.apart (off := 96) (n := 296) (span.mono w.frame.off)
      (by dsimp only; decide)
  have wide {b : Word} {k : Nat} (span : Span (Wide H I old) b k)
      (away : DisjointRead old 296 b k) : Span (StackArea.Off ⟨base old, depth, 392⟩) b k :=
    ⟨span.1, fun i hi => (span.2 i hi).elim
      (fun mem => w.frame.off _ (mem.input (away i hi))) (held.records _)⟩
  have lined : (base old - word 312).toNat % 8 = 0 := by
    have := w.frame.aligned
    dsimp only at this
    rw [StackArea.below_nat (by omega)]
    omega
  have writes : Span p.writable (base old - word 312) 156 :=
    held.low (k := 312) (n := 156) held.write (by dsimp only; omega) (by dsimp only; omega)
  have reads : Span p.readable (base old - word 312) 156 :=
    held.low (k := 312) (n := 156) held.read (by dsimp only; omega) (by dsimp only; omega)
  have dupFrame : DupFrame p (dispatchBase old) vm main 1003 := {
    link := by
      rw [lowBase]
      exact ⟨lined, by simpa [word] using reads.field 0 8 (by decide)⟩
    write := by rw [lowBase]; exact writes
    clear := low w.engine.off
    away := low w.items.off
    flag := low (barrier.mono w.frame.off)
    items := w.items.read }
  have parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
      some (⟨118, []⟩, bytes.drop (pos + 1)) := by
    rw [byte]
    rfl
  have backing : Span (Wide H I old) value item.length := input.1.mono fun _ => Wide.input
  have given := sliceItem (p := p) (live := Wide H I old) (m := m) (old := old) elem
    (fun i hi => (ready.kept.byte backing (outside input.1) hi).trans (contents i hi))
    ⟨input.2, backing, outside input.1, by omega, contents⟩
  obtain ⟨u, path, after, -, second, slots, -, kept, saved⟩ :=
    PushReady.dupSaved (r := fun _ => g) ready given valid env.held env.setup env.images env.parser
      script1 env.code env.dispatch
      ⟨helper.2.2, helper.1, helper.2.1.mono fun _ => Wide.input, outside helper.2.1⟩ env.table
      env.clear env.free env.frame env.array dupFrame
      (fun _ _ span away => low (wide span away)) (by
        rw [lowBase, BitVec.toNat_add, StackArea.below_nat (by omega)]
        change (readLE m (g + 16) 8).toNat < ((base old).toNat - 312 + 128) % 2 ^ 64
        have := (base old).isLt
        omega) bound limit small inside parsed rfl
  obtain ⟨frame, grown, w1⟩ := w.stepped after.kept script
  refine ⟨u, path, ⟨after.rebase, w1, frame, grown, ?_, saved, slots⟩, ?_⟩
  · have engine := w.engine.off
    have clear := env.clear
    intro off k size token length charge
    have part {q : Word} {n : Nat} (h : DisjointRead q n vm 440) :
        DisjointRead q n (vm + word off) k :=
      h.field off k size
    have dispatch : DisjointRead (dispatchBase old) 208 vm 440 := by
      rw [dispatch_below]
      have := belowFrame (deep := 176) (size := 208) held engine (by dsimp only; omega)
        (by dsimp only; omega)
      exact this
    have slot : DisjointRead (StackPush.slot main (d + 1)) 24 vm 440 :=
      apart.storeField (24 * (d + 1)) 24 (by omega)
    refine kept _ _ (clear.field (off := word off) (j := k) ?_) (part dispatch)
      (part dupFrame.clear) (field_apart (at_ := 176) (size := 88) size (by omega) (by decide))
      (field_apart (at_ := 376) (size := 8) size (by omega) (by decide))
      (field_apart (at_ := 296) (size := 8) size (by omega) (by decide)) (part slot)
    rw [word, BitVec.toNat_ofNat]
    omega
  have slice := second.1
  have base_ : sliceBase (value - word 1) 0 (vcap.toNat + 1) 0x14 = value := by
    have := given.1.1
    exact this.symm.trans elem.1
  have cap_ : sliceCapacity 0 (vcap.toNat + 1) 0x14 = vcap :=
    given.1.2.2.symm.trans elem.2.2
  dsimp only at slice
  rwa [base_, cap_] at slice

end BtcLean.Impl.ISA.RV64.ScriptHash
