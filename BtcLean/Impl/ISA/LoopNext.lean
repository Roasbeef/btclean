import BtcLean.Impl.ISA.LoopStretch

/-!
  # The start of another script in btcd's loop

  At the end of a script btcd goes on with the next one. It clears the altstack
  and some numbers of the engine, and it stores a new tokenizer record. The next
  script can be the next one of the list, the script of a P2SH output or the
  script of a witness program. This module does not depend on the architecture.

  Checked claims:
  * If the words at the start of a script are in place, then the loop is ready
    for its first opcode, with the initial state of the Script rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState Token)

/-- The loop for another script. The other parts do not depend on the script. -/
def Job.next (j : Job) (ctx : Context) (pl : Place) : Job := { j with ctx := ctx, pl := pl }

/-- The place before the first opcode of a script that starts with the given
stack. The set `J` has new inputs. -/
def Turn.start (w : Turn) (J : Word → Prop) (stack : List (List UInt8)) (weight : Int)
    (spare : Nat) : Turn :=
  { w with
    pos := 0
    st := .initial stack weight
    I := fun x => w.I x ∨ J x
    spare := spare }

/-- What the memory holds when a script starts. The run of the scripts before
does not matter here. -/
structure Started (j : Job) (w : Turn) (m : Memory) : Prop where
  /-- The fixed fields and the script. -/
  engine : Engine j.p w.I j.ctx j.pl m
  /-- The main stack. -/
  stack : ∃ items, w.st.stack = items.map Item.bytes ∧
    Stacked j.p w.I m (j.pl.vm + 296) j.pl.main j.pl.rows items
  /-- The altstack is empty. -/
  altStack : readLE m (j.pl.vm + 328) 8 = 0
  /-- No opcode is counted. -/
  count : readLE m (j.pl.vm + 376) 8 = 0
  /-- No OP_CODESEPARATOR was executed. -/
  separator : readLE m (j.pl.vm + 168) 8 = 0
  /-- The tokenizer is before the first opcode. -/
  token : TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap 0 m
  /-- The number of the last opcode is minus one. -/
  position : readLE m (j.pl.vm + 208) 4 = 0xffffffff
  /-- The script parses. -/
  parsed : Spend.Parses j.ctx.script
  /-- The rules of the script fit all opcodes. -/
  mode : ∀ t ∈ Token.readAll j.ctx.script, Mode m j.pl t.opcode j.ctx.sigVersion
  /-- The record of the script path. -/
  tap : TapHolds j.p w.I j.pl.tap w.st m j.ctx.sigVersion
  /-- There is enough heap for every opcode, and the reserve is there. -/
  enough : j.ctx.script.length * j.fee + j.hoard w.st.validationWeight w.room + w.spare ≤
    j.H.room m

variable {j : Job} {w : Turn} {m heap : Memory} {ctx : Context} {pl : Place} {J : Word → Prop}
  {stack : List (List UInt8)} {weight : Int} {spare cost : Nat}

/-- The frame of the loop when some fresh bytes become inputs. -/
theorem Primed.stretch_joined (h : Primed j w m)
    (spent : GoSpent j.H w.a.sp (stretchWords j w) cost m heap)
    (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x) :
    GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap :=
  (h.stretch spent).2.protect (fun x new => h.frame.used.free_off h.frame.held (fresh x new).2)
    fun x new => GoHeap.fresh_safe h.frame.used.whole (fresh x new).2 (fresh x new).1

/-- The cells of the next script are those of the last one, apart from the
record of the script path. -/
theorem cells_next {conds : Word} {room : Nat} {r : Word × Nat}
    (same : pl.vm = j.pl.vm ∧ pl.main = j.pl.main ∧ pl.alt = j.pl.alt ∧
      pl.rows = j.pl.rows)
    (mem : r ∈ cells pl conds room ctx.sigVersion) :
    r ∈ cells j.pl conds room j.ctx.sigVersion ∨ r ∈ tapWords pl.tap ctx.sigVersion := by
  unfold cells at *
  rw [same.1, same.2.1, same.2.2.1, same.2.2.2] at mem
  exact (List.mem_append.mp mem).imp_left (List.mem_append_left _)

/-- The loop is ready for the first opcode of a script. The last script left no
open conditional. The set `J` has the new inputs. None of them is in a word that the
loop owns. -/
theorem Primed.renew (h : Primed j w m) (grown : j.H.Grown cost m heap)
    (kept : ∀ x, w.I x → heap x = m x)
    (frame : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap)
    (clear : ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
      r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x)
    (same : pl.vm = j.pl.vm ∧ pl.main = j.pl.main ∧ pl.alt = j.pl.alt ∧
      pl.rows = j.pl.rows)
    (tap : ∀ r ∈ tapWords pl.tap ctx.sigVersion,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) r.1 r.2 heap ∧
        ∀ q, q ∈ stillWords j.pl.vm ∨ q ∈ cells j.pl w.conds w.room j.ctx.sigVersion → Apart q r)
    (pair : (tapWords pl.tap ctx.sigVersion).Pairwise Apart)
    (slice : readLE heap (j.pl.vm + 352) 8 = w.conds ∧ readLE heap (j.pl.vm + 360) 8 = 0 ∧
      readLE heap (j.pl.vm + 368) 8 = word w.room)
    (start : Started (j.next ctx pl) (w.start J stack weight spare) heap) :
    Primed (j.next ctx pl) (w.start J stack weight spare) heap := by
  have old := h.holds
  have join {r : Word × Nat} (own : GoOwned j.p j.H w.a w.I r.1 r.2 m)
      (away : ∀ x, J x → ¬Hits r x) : GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) r.1 r.2 heap :=
    { own.after grown with
      apart := fun x mem => mem.elim (own.apart x) fun new => Nat.le_of_not_lt (away x new) }
  have whole : ∀ r ∈ cells pl w.conds w.room ctx.sigVersion,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) r.1 r.2 heap := fun r mem =>
    (cells_next (j := j) same mem).elim
      (fun mem => join (old.owned r mem) fun x new => clear x new r (.inr mem))
      fun mem => (tap r mem).1
  have table : pl.vm = j.pl.vm := same.1
  exact {
    frame := frame
    area := h.area
    holds := {
      owned := whole
      apart := by
        have before := old.apart
        change (cells pl w.conds w.room ctx.sigVersion).Pairwise Apart
        unfold cells at before ⊢
        rw [same.1, same.2.1, same.2.2.1, same.2.2.2]
        rw [List.pairwise_append] at before ⊢
        exact ⟨before.1, pair, fun q one r two => (tap r two).2 q
          (.inr (List.mem_append_left _ one))⟩
      still := fun r mem => by
        have mem : r ∈ stillWords j.pl.vm := by rwa [← table]
        exact join (old.still r mem) fun x new => clear x new r (.inl mem)
      clear := fun r mem q two => by
        have mem : r ∈ stillWords j.pl.vm := by rwa [← table]
        exact (cells_next (j := j) same two).elim (old.clear r mem q)
          fun two => (tap q two).2 r (.inl mem)
      engine := start.engine
      stack := start.stack
      altStack := ⟨[], rfl, start.altStack, Nat.zero_le _, trivial, nofun⟩
      record := by
        change readLE heap (pl.vm + 352) 8 = _ ∧ readLE heap (pl.vm + 360) 8 = _ ∧
          readLE heap (pl.vm + 368) 8 = _
        rw [table]
        exact slice
      conditions := ⟨old.conditions.1, Nat.zero_le _, old.conditions.2.2.1, trivial⟩
      count := ⟨start.count, Nat.zero_le _⟩
      separator := ⟨start.separator, Nat.zero_le _⟩
      tap := start.tap }
    token := ⟨start.token, Nat.zero_le _⟩
    position := ⟨(congrArg (·.truncate 32 + 1) start.position).trans
      (show (0xffffffff : Word).truncate 32 + 1 = 0#32 by decide), le_rfl⟩
    nested := le_rfl
    parsed := start.parsed
    parses := start.parsed
    reaches := ⟨[], rfl⟩
    mode := start.mode
    extra := j.steady _ _ _ _ h.extra fun x mem => ⟨.inl mem, kept x mem⟩
    enough := start.enough }

/-- A byte that was free at the start is in no word that the loop owns. -/
theorem Primed.fresh_clear (h : Primed j w m) {x : Word} (fresh : ¬j.H.live m x) {r : Word × Nat}
    (mem : r ∈ stillWords j.pl.vm ∨ r ∈ cells j.pl w.conds w.room j.ctx.sigVersion) :
    ¬Hits r x := fun hit => by
  obtain ⟨i, lt, rfl⟩ := hit.offset
  exact fresh ((mem.elim (h.holds.still r) (h.holds.owned r)).safe.2 i lt).live

/-- The same after changes that the loop may make. All new inputs were free
before. -/
theorem Primed.next (h : Primed j w m)
    (spent : GoSpent j.H w.a.sp (stretchWords j w) cost m heap)
    (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x)
    (same : pl.vm = j.pl.vm ∧ pl.main = j.pl.main ∧ pl.alt = j.pl.alt ∧
      pl.rows = j.pl.rows)
    (tap : ∀ r ∈ tapWords pl.tap ctx.sigVersion,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) r.1 r.2 heap ∧
        ∀ q, q ∈ stillWords j.pl.vm ∨ q ∈ cells j.pl w.conds w.room j.ctx.sigVersion → Apart q r)
    (pair : (tapWords pl.tap ctx.sigVersion).Pairwise Apart)
    (slice : readLE heap (j.pl.vm + 352) 8 = w.conds ∧ readLE heap (j.pl.vm + 360) 8 = 0 ∧
      readLE heap (j.pl.vm + 368) 8 = word w.room)
    (start : Started (j.next ctx pl) (w.start J stack weight spare) heap) :
    Primed (j.next ctx pl) (w.start J stack weight spare) heap :=
  h.renew spent.grown (h.stretch spent).1 (h.stretch_joined spent fresh)
    (fun x new _ mem => h.fresh_clear (fresh x new).2 mem) same tap pair slice start

end BtcLean.Impl.ISA.Loop
