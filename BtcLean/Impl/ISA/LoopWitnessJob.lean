import BtcLean.Impl.ISA.LoopSpread

/-!
  # The script of a version-zero witness program in btcd's loop

  btcd puts the witness script at the end of its list and gives it the other items of
  the witness as its main stack. The loop then runs it under the rules of SegWit. This
  module does not depend on the architecture.

  Checked claims:
  * After these changes the loop is ready for the first opcode of the witness script.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

/-- The loop for a witness script. It is the last one of the list at `table`. -/
def Job.witness (j : Job) (table text : Word) (cap : Nat) (script : List UInt8) : Job :=
  j.next { j.ctx with script := script, sigVersion := .witnessV0 }
    { j.pl with table := table, count := j.pl.count + 1, index := j.pl.count, text := text,
                cap := cap }

variable {j : Job} {w : Turn} {m heap : Memory} {cost cap spare : Nat} {table text : Word}
  {script : List UInt8} {items : List Item} {J : Word → Prop} {ex : List (Word × Nat)}

/-- The loop is ready for the witness script. The main stack has the given items. The
set `J` has the new inputs, and none of them is in a word that the loop owns. -/
theorem Ready.program (h : Ready j w m) (E : Extra j w ex m)
    (spent : GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m heap)
    (frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap)
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x)
    (closed : w.st.conditions = [])
    (stack : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main 1003 items)
    (small : items.length ≤ 1000)
    (scripts : readLE heap (j.pl.vm + 128) 8 = table ∧
      readLE heap (j.pl.vm + 136) 8 = word (j.pl.count + 1))
    (entry : ScriptAt j.p (fun x => w.I x ∨ J x) heap table j.pl.count text cap script)
    (index : readLE heap (j.pl.vm + 152) 8 = word j.pl.count)
    (zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0 ∧
      readLE heap (j.pl.vm + 168) 8 = 0)
    (token : TokenAt j.pl.vm text script.length cap 0 heap ∧
      readLE heap (j.pl.vm + 208) 4 = 0xffffffff)
    (parsed : Spend.Parses script)
    (mode : j.pl.tap = 0 ∧ readLE m (j.pl.vm + 392) 8 ≠ 0 ∧ readLE m (j.pl.vm + 384) 8 = 0)
    (enough : script.length * j.fee + spare ≤ j.H.room heap) :
    Ready (j.witness table text cap script) (w.start J (items.map Item.bytes) 0 spare) heap := by
  obtain ⟨same, _, record, fields⟩ := h.spread E spent
  have e := h.holds.engine
  have grow : ∀ x, w.I x → (w.I x ∨ J x) ∧ heap x = m x := fun x mem => ⟨.inl mem, same x mem⟩
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  refine h.renew spent.grown same frame clear ⟨rfl, rfl, rfl⟩ nofun .nil ?_ ?_
  · have old := h.holds.record
    rw [closed] at old
    exact ⟨(part (off := 352) (n := 24) 0 8 record (by decide) (by decide)).trans old.1,
      (part (off := 352) (n := 24) 8 8 record (by decide) (by decide)).trans old.2.1,
      (part (off := 352) (n := 24) 16 8 record (by decide) (by decide)).trans old.2.2⟩
  have program := part (off := 384) (n := 48) 8 8 fields (by decide) (by decide)
  have number := part (off := 384) (n := 48) 0 8 fields (by decide) (by decide)
  have wide : Stacked j.p (fun x => w.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main 1003 items :=
    ⟨stack.1, stack.2.1, stack.2.2.1, fun y mem => item_kept (stack.2.2.2 y mem)
      fun _ one => ⟨.inl one, rfl⟩⟩
  exact {
    engine := e.next grow ⟨rfl, rfl, rfl⟩ rfl scripts ⟨index, Nat.lt_succ_self _⟩ entry
      ((part (off := 384) (n := 48) 40 8 fields (by decide) (by decide)).trans e.tap)
    stack := ⟨items, rfl, wide⟩
    small := by
      change (items.map Item.bytes).length ≤ 1000
      rwa [List.length_map]
    altStack := zeros.1
    count := zeros.2.1
    separator := zeros.2.2
    token := token.1
    position := token.2
    parsed := parsed
    mode := fun _ _ => ⟨mode.1, fun none => mode.2.1 (program.symm.trans none),
      number.trans mode.2.2⟩
    tap := trivial
    enough := enough }

end BtcLean.Impl.ISA.Loop
