import BtcLean.Impl.ISA.LoopSaved

/-!
  # The state of the loop at the redeem script of a P2SH input

  btcd appends the redeem script to its list and puts the items below it back on
  the main stack. Both the list and the stack change, so this step is not the
  default case. This module does not depend on the architecture.

  Checked claims:
  * If the memory has the longer list and the restored stack, then the loop is
    ready for the first opcode of the new script.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)

/-- The loop for a script of a new list. The list starts at `table` and has
`count` scripts. -/
def Job.relist (j : Job) (table : Word) (count i : Nat) (text : Word) (cap : Nat)
    (script : List UInt8) : Job :=
  j.next { j.ctx with script := script }
    { j.pl with table := table, count := count, index := i, text := text, cap := cap }

variable {j : Job} {w : Turn} {m heap : Memory} {cost : Nat}

/-- After the stores of the P2SH case the loop is ready for the script with the
number `i` in the new list. The main stack has the given items. The set `J` has
bytes of new objects that become inputs. -/
theorem Primed.restored {i count cap spare : Nat} {table text : Word} {script : List UInt8}
    {items : List Item} {J : Word → Prop} (h : Primed j w m)
    (spent : GoSpent j.H w.a.sp (turnWords j.pl) cost m heap)
    (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x)
    (closed : w.st.conditions = []) (base : j.ctx.sigVersion = .base)
    (stack : Stacked j.p (fun x => w.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (small : items.length ≤ 1000)
    (scripts : readLE heap (j.pl.vm + 128) 8 = table ∧ readLE heap (j.pl.vm + 136) 8 = word count)
    (entry : ScriptAt j.p (fun x => w.I x ∨ J x) heap table i text cap script)
    (index : readLE heap (j.pl.vm + 152) 8 = word i ∧ i < count)
    (zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0 ∧
      readLE heap (j.pl.vm + 168) 8 = 0)
    (token : TokenAt j.pl.vm text script.length cap 0 heap ∧
      readLE heap (j.pl.vm + 208) 4 = 0xffffffff)
    (parsed : Spend.Parses script)
    (mode : j.pl.tap = 0 ∧ (readLE m (j.pl.vm + 392) 8 = 0 ∨
      ∀ t ∈ Token.readAll script, Bare t.opcode))
    (enough : script.length * j.fee + spare ≤ j.H.room heap) :
    Ready (j.relist table count i text cap script) (w.start J (items.map Item.bytes) 0 spare)
      heap := by
  have wide := turn_spent (w := w) spent
  obtain ⟨record, fields⟩ := h.turn_kept spent
  have same := (h.stretch wide).1
  have e := h.holds.engine
  have grow : ∀ x, w.I x → (w.I x ∨ J x) ∧ heap x = m x := fun x mem => ⟨.inl mem, same x mem⟩
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have version : ({ j.ctx with script := script } : Script.Context).sigVersion = .base := base
  have few : (items.map Item.bytes).length + 0 ≤ 1000 := by rwa [List.length_map]
  refine ⟨h.next wide fresh ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_ ?_, few⟩
  · rw [version]
    nofun
  · rw [version]
    exact .nil
  · have old := h.holds.record
    rw [closed] at old
    exact ⟨(part (off := 352) (n := 24) 0 8 record (by decide) (by decide)).trans old.1,
      (part (off := 352) (n := 24) 8 8 record (by decide) (by decide)).trans old.2.1,
      (part (off := 352) (n := 24) 16 8 record (by decide) (by decide)).trans old.2.2⟩
  have program := part (off := 384) (n := 48) 8 8 fields (by decide) (by decide)
  exact {
    engine := e.next grow ⟨rfl, rfl, rfl, rfl⟩ rfl scripts index entry
      ((part (off := 384) (n := 48) 40 8 fields (by decide) (by decide)).trans e.tap)
    stack := ⟨items, rfl, stack⟩
    altStack := zeros.1
    count := zeros.2.1
    separator := zeros.2.2
    token := token.1
    position := token.2
    parsed := parsed
    mode := fun t mem => by
      change Mode heap _ _ j.ctx.sigVersion
      rw [base]
      exact ⟨mode.1, mode.2.imp (fun none => program.trans none) fun all => all t mem⟩
    tap := by
      change TapHolds _ _ _ _ _ j.ctx.sigVersion
      rw [base]
      trivial
    enough := by
      rw [Job.hoard_other (by change j.ctx.sigVersion ≠ _; rw [base]; decide)]
      exact enough }

end BtcLean.Impl.ISA.Loop
