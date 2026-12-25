import BtcLean.Impl.ISA.X86.PopRun

/-!
  # A call that removes the top stack item on x86-64

  Checked claims:
  * After the call of nipN with the index zero the caller has the header of the
    item. Of its own words it loses only the two lowest ones.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret stk main ptr len cap : Word} {depth cost n : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {u : State}

/-- One pop from its call to its return. -/
theorem Stage.removed (b : Stage p H L rs sp g depth I start first l cost m)
    (mine : (stk + 8, 8) ∈ rs) (at_ : Enters btcdAMD64NipNBase ret sp g m u)
    (canonical : ret.toNat < 2 ^ 47) (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN))
    (user : Canonical p) (deep : 144 ≤ depth) (u0 : u.regs 0 = stk) (u3 : u.regs 3 = 0)
    (header : Source p H ⟨sp, depth, L.top⟩ m stk 8) (table : readLE m stk 8 = main)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I (stk + 8) 8 m)
    (size : readLE m (stk + 8) 8 = word (n + 1)) (small : n + 1 < 2 ^ 31)
    (slot : Source p H ⟨sp, depth, L.top⟩ m (main + word (24 * n)) 24)
    (item : SliceAt m (main + word (24 * n)) ptr len cap) (avoid : Avoid l [(0, 16)] L.top)
    (fits : 16 ≤ L.frame) :
    CheckedArrives p u fun t => (Runs ret sp g t ∧ t.regs 0 = ptr ∧ t.regs 3 = len ∧
        t.regs 1 = cap ∧ t.regs 7 = 0) ∧
      GoEffect p writerAssert H sp ([(stk + 8, 8)] ++ [(sp, 16)]) 0 m t.mem ∧
      Stage p H L rs sp g depth I start first l cost t.mem ∧
      readLE t.mem (stk + 8) 8 = word n := by
  have some' : 8 ≤ depth := by omega
  have inner : 8 + 136 ≤ depth := by omega
  have room : 24 ≤ 8 + L.top := by unfold Layout.top; omega
  have k := b.kept.entered at_ some'
  have still {a : Word} {c : Nat} (source : Source p H ⟨sp, depth, L.top⟩ m a c) :
      readLE u.mem a c = readLE m a c := k.word source
  have part (off : Nat) (le : off + 8 ≤ 24) := k.load slot off 8 le
  refine arrives_mono (Pop.pop_run (n := n) (ptr := ptr) (len := len) (cap := cap)
    (at_.enter b.kept.frame nip inner room canonical) nip user le_rfl u0 u3
    (b.kept.passes at_ inner room header) ((still header).trans table)
    (at_.owned b.kept.frame inner room own) ((still (.owned own)).trans size) small
    (b.kept.passes at_ inner room slot)
    ⟨(part 0 (by decide)).trans item.1, (part 8 (by decide)).trans item.2.1,
      (part 16 (by decide)).trans item.2.2⟩) fun t ⟨back, t0, t3, t1, t7, value, effect⟩ => ?_
  have ⟨e, b⟩ := b.visit (qs := [(stk + 8, 8)]) at_ some' effect
    (fun q mem => by rwa [List.mem_singleton.mp mem])
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact own) avoid fits
  exact ⟨⟨at_.back back, t0, t3, t1, t7⟩, e, b, value⟩

end BtcLean.Impl.ISA.X86
