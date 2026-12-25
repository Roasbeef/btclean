import BtcLean.Impl.ISA.X86.OpCheckSigItems
import BtcLean.Impl.ISA.X86.PopRun

/-!
  # One pop from the data stack on x86-64

  Checked claims:
  * An item fits when its slot exists, and a stored header holds its words.
  * A routine that calls NipN with index zero gets the slice header of the top
    item, and the data stack is one item shorter.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g main ret vm ptr len room : Word}
  {depth n cap j cost : Nat} {I : Word → Prop} {start first m : Memory} {u : State} {l : Fields}
  {rs : List (Word × Nat)}

/-- The three words of a slice header, in the order in which the code stores
them. -/
theorem header_stored {m1 m2 m3 m4 : Memory} {a size : Word}
    (one : m2 = storeLE 8 m1 (a + 8) size) (two : m3 = storeLE 8 m2 (a + 16) size)
    (three : m4 = storeLE 8 m3 a ptr) : SliceAt m4 a ptr size size := by
  rw [show a = a + 0 from (BitVec.add_zero a).symm] at three
  subst one two three
  refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩ <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- The length of the data stack after one more item. -/
theorem next_length (n : Nat) : word n + 1 = word (n + 1) := by
  rw [word, word, BitVec.ofNat_add]
  rfl

/-- An item fits when its slot exists. -/
theorem slot_fits (h : Items p H ⟨sp, depth, L.top⟩ I m vm main n cap) :
    ¬(word cap).toNat < (word (n + 1)).toNat := by
  have room := h.room
  have small := h.small
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- One pop from its call to its return. -/
theorem pop_call (b : Stage p H L rs sp g depth I start first l cost m)
    (mine : (vm + 296, 8) ∈ rs) (at_ : Enters btcdAMD64NipNBase ret sp g m u)
    (canonical : ret.toNat < 2 ^ 47)
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (deep : 144 ≤ depth) (high : 16 ≤ L.frame)
    (u0 : u.regs 0 = vm + 288) (u3 : u.regs 3 = 0)
    (items : Items p H ⟨sp, depth, L.top⟩ I m vm main n cap) (small : j + 1 < 2 ^ 31)
    (size : readLE m (vm + 296) 8 = word (j + 1))
    (slot : Source p H ⟨sp, depth, L.top⟩ m (main + word (24 * j)) 24)
    (item : SliceAt m (main + word (24 * j)) ptr len room) (avoid : Avoid l [(0, 16)] L.top) :
    CheckedArrives p u fun t => (Runs ret sp g t ∧ t.regs 0 = ptr ∧ t.regs 3 = len ∧
        t.regs 1 = room ∧ t.regs 7 = 0) ∧
      GoEffect p writerAssert H sp ([(vm + 296, 8)] ++ [(sp, 16)]) 0 m t.mem ∧
      Stage p H L rs sp g depth I start first l cost t.mem ∧
      Items p H ⟨sp, depth, L.top⟩ I t.mem vm main n cap ∧
      readLE t.mem (vm + 296) 8 = word j := by
  have some' : 8 ≤ depth := by omega
  have inner : 8 + 136 ≤ depth := by omega
  have tall : 16 ≤ L.top := by unfold Layout.top; omega
  have fits : 24 ≤ 8 + L.top := by omega
  have up : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have k := b.kept.entered at_ some'
  have still {a : Word} {c : Nat} (source : Source p H ⟨sp, depth, L.top⟩ m a c) :
      readLE u.mem a c = readLE m a c := k.word source
  have part (off : Nat) (le : off + 8 ≤ 24) := k.load slot off 8 le
  refine arrives_mono (Pop.pop_run (n := j) (ptr := ptr) (len := len) (cap := room)
    (at_.enter b.kept.frame nip inner fits canonical) nip user le_rfl u0 u3
    (b.kept.passes at_ inner fits items.table.1) ((still items.table.1).trans items.table.2)
    (by rw [up]; exact at_.owned b.kept.frame inner fits items.count)
    (by rw [up]; exact (still (.owned items.count)).trans size) small
    (b.kept.passes at_ inner fits slot)
    ⟨(part 0 (by decide)).trans item.1, (part 8 (by decide)).trans item.2.1,
      (part 16 (by decide)).trans item.2.2⟩) fun t ⟨back, t0, t3, t1, t7, value, effect⟩ => ?_
  rw [up] at value effect
  have ⟨e, b⟩ := b.visit (qs := [(vm + 296, 8)]) at_ some' effect
    (fun q mem => by rwa [List.mem_singleton.mp mem])
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact items.count) avoid high
  have frame := k.frame
  have clear (off : Word) (gap : ∀ i : Fin 8, 8 ≤ (off + BitVec.ofNat 64 i.val - 296).toNat)
      (source : Source p H ⟨sp, depth, L.top⟩ m (vm + off) 8) :
      Clear ([(vm + 296, 8)] ++ [(sp, 16)]) (vm + off) 8 := fun r mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact DisjointRead.atOffsets vm gap
    simpa [word] using frame.held.apart (off := 0) source.2.2 (show 0 + 16 ≤ L.top by omega)
  exact ⟨⟨at_.back back, t0, t3, t1, t7⟩, e, b,
    items.after e (clear 288 (by decide) items.table.1) (clear 304 (by decide) items.limit.1),
    value⟩

end BtcLean.Impl.ISA.X86.PayToHash
