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

/-- The loop for the last script of a witness program, under the rules `v`. The checker is
`c`, and the premises of the opcode proofs are `extra`. -/
def Job.last (j : Job) (v : Script.SigVersion) (c : Script.SignatureChecker)
    (extra : (Word → Prop) → Memory → Prop)
    (steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap)
    (table text : Word) (cap : Nat) (script : List UInt8) : Job :=
  { j with
    ctx := { j.ctx with script := script, sigVersion := v, checker := c }
    pl := { j.pl with table := table, count := j.pl.count + 1, index := j.pl.count, text := text,
                      cap := cap }
    extra := extra
    steady := steady }

/-- The loop is ready for the last script. The main stack has the given items. The set `J`
has the new inputs, and none of them is in a word that the loop owns. The record of the
script path is at the pointer of the engine. -/
theorem Primed.last {v : Script.SigVersion} {c : Script.SignatureChecker} {weight : Int}
    {extra : (Word → Prop) → Memory → Prop}
    {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
      (∀ x, I x → J x ∧ heap x = m x) → extra J heap}
    (h : Primed j w m) (E : Extra j w ex m)
    (spent : GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m heap)
    (frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap)
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x)
    (closed : w.st.conditions = [])
    (stack : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (scripts : readLE heap (j.pl.vm + 128) 8 = table ∧
      readLE heap (j.pl.vm + 136) 8 = word (j.pl.count + 1))
    (entry : ScriptAt j.p (fun x => w.I x ∨ J x) heap table j.pl.count text cap script)
    (index : readLE heap (j.pl.vm + 152) 8 = word j.pl.count)
    (zeros : readLE heap (j.pl.vm + 328) 8 = 0 ∧ readLE heap (j.pl.vm + 376) 8 = 0 ∧
      readLE heap (j.pl.vm + 168) 8 = 0)
    (token : TokenAt j.pl.vm text script.length cap 0 heap ∧
      readLE heap (j.pl.vm + 208) 4 = 0xffffffff)
    (parsed : Spend.Parses script)
    (tap : ∀ r ∈ tapWords j.pl.tap v,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) r.1 r.2 heap ∧
        ∀ q, q ∈ stillWords j.pl.vm ∨ q ∈ cells j.pl w.conds w.room j.ctx.sigVersion → Apart q r)
    (record : TapHolds j.p (fun x => w.I x ∨ J x) j.pl.tap
      (.initial (items.map Item.bytes) weight) heap v)
    (mode : ∀ op, Mode m j.pl op v) (more : extra (fun x => w.I x ∨ J x) heap)
    (enough : script.length * j.fee + (j.last v c extra steady table text cap script).hoard
      weight w.room + spare ≤ j.H.room heap) :
    Primed (j.last v c extra steady table text cap script)
      (w.start J (items.map Item.bytes) weight spare) heap := by
  obtain ⟨same, _, slice, fields⟩ := h.spread E spent
  have e := h.holds.engine
  have grow : ∀ x, w.I x → (w.I x ∨ J x) ∧ heap x = m x := fun x mem => ⟨.inl mem, same x mem⟩
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have program : readLE heap (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 :=
    part (off := 384) (n := 48) 8 8 fields (by decide) (by decide)
  have number : readLE heap (j.pl.vm + 384) 8 = readLE m (j.pl.vm + 384) 8 :=
    part (off := 384) (n := 48) 0 8 fields (by decide) (by decide)
  have wide : Stacked j.p (fun x => w.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main j.pl.rows items :=
    ⟨stack.1, stack.2.1, stack.2.2.1, fun y mem => item_kept (stack.2.2.2 y mem)
      fun _ one => ⟨.inl one, rfl⟩⟩
  have late : ∀ op, Mode heap j.pl op v := fun op => by
    have := mode op
    cases v <;> simpa only [Mode, program, number] using this
  have pair : (tapWords j.pl.tap v).Pairwise Apart := by
    cases v with
    | base => exact .nil
    | witnessV0 => exact .nil
    | tapscript =>
      refine List.pairwise_pair.mpr fun x one two => ?_
      dsimp only [Hits] at one two
      bv_omega
  have old := h.holds.record
  rw [closed] at old
  have R : Primed (j.next { j.ctx with script := script, sigVersion := v, checker := c }
      { j.pl with table := table, count := j.pl.count + 1, index := j.pl.count, text := text,
                  cap := cap }) (w.start J (items.map Item.bytes) weight spare) heap := by
    refine h.renew spent.grown same frame clear ⟨rfl, rfl, rfl, rfl⟩ tap pair
      ⟨(part (off := 352) (n := 24) 0 8 slice (by decide) (by decide)).trans old.1,
        (part (off := 352) (n := 24) 8 8 slice (by decide) (by decide)).trans old.2.1,
        (part (off := 352) (n := 24) 16 8 slice (by decide) (by decide)).trans old.2.2⟩ ?_
    exact {
      engine := e.next grow ⟨rfl, rfl, rfl, rfl⟩ rfl scripts ⟨index, Nat.lt_succ_self _⟩ entry
        ((part (off := 384) (n := 48) 40 8 fields (by decide) (by decide)).trans e.tap)
      stack := ⟨items, rfl, wide⟩
      altStack := zeros.1
      count := zeros.2.1
      separator := zeros.2.2
      token := token.1
      position := token.2
      parsed := parsed
      mode := fun t _ => by
        have := late t.opcode
        cases v <;> exact this
      tap := record
      enough := enough }
  exact { R with extra := more }

/-- The loop is ready for the witness script. The main stack has the given items. The
set `J` has the new inputs, and none of them is in a word that the loop owns. -/
theorem Primed.program (h : Primed j w m) (E : Extra j w ex m)
    (spent : GoSpent j.H w.a.sp (ex ++ turnWords j.pl) cost m heap)
    (frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap)
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x)
    (closed : w.st.conditions = [])
    (stack : Stacked j.p w.I heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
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
    Primed (j.witness table text cap script) (w.start J (items.map Item.bytes) 0 spare) heap := by
  have R := h.last (v := .witnessV0) (c := j.ctx.checker) (weight := 0) (extra := j.extra)
    (steady := j.steady) (spare := spare) E spent frame clear closed stack scripts entry index
    zeros token parsed nofun trivial (fun _ => mode)
    (j.steady _ _ _ _ h.extra fun x mem => ⟨.inl mem, (h.spread E spent).1 x mem⟩)
    (by rwa [Job.hoard_other (by change Script.SigVersion.witnessV0 ≠ _; decide)])
  exact R

end BtcLean.Impl.ISA.Loop
