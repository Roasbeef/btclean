import BtcLean.Impl.ISA.LoopWitnessJob
import BtcLean.Impl.ISA.X86.LoopHalted
import BtcLean.Impl.ISA.X86.LoopSwitched
import BtcLean.Impl.ISA.X86.WitnessTurnStart

/-!
  # The start of the last script on x86-64

  The witness program put its script on the list. It is a witness script or a tapscript.
  Step goes on with this script if it is not empty.

  Checked claims:
  * The loop calls Step for the first opcode of the script. The main stack has the stack
    of the program.
  * If the script is empty, then the engine is done with these items.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m : Memory} {link new text : Word}
  {rest : List Item} {v : View} {cost d room spare : Nat} {s : State}
  {J : Word → Prop} {script : List UInt8} {ex : List (Word × Nat)}
  {back : Word} {o : Nat → Word} {heap out : Memory} {ver : Script.SigVersion}
  {c : Script.SignatureChecker} {weight : Int} {extra : (Word → Prop) → Memory → Prop}
  {steady : ∀ (I J : Word → Prop) (m heap : Memory), extra I m →
    (∀ x, I x → J x ∧ heap x = m x) → extra J heap}

/-- The new inputs are apart from the words of the loop, and the frame of the loop allows
them. They were free, or they are in ranges that Step may write. -/
theorem Between.joined (h : Between j w back o ex cost m heap)
    (fresh : ∀ x, J x → j.H.live heap x ∧ (¬j.H.live m x ∨ ∃ r ∈ ex, Hits r x)) :
    GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap ∧
      ∀ x, J x → ∀ r, r ∈ stillWords j.pl.vm ∨
        r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → ¬Hits r x := by
  have f := h.ready.frame
  refine ⟨h.steady.2.protect (fun x new => ?_) fun x new => ?_, fun x new q one hit => ?_⟩
  · rcases (fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact f.used.free_off f.held free
    · obtain ⟨i, lt, rfl⟩ := inside.offset
      exact (h.free r mem).1.off.2 i lt
  · rcases (fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact GoHeap.fresh_safe f.used.whole free (fresh x new).1
    · obtain ⟨i, lt, rfl⟩ := inside.offset
      exact ((h.free r mem).1.after h.spent.grown).safe.2 i lt
  · rcases (fresh x new).2 with free | ⟨r, mem, inside⟩
    · exact fresh_clear (J := fun y => y = x) h.ready (fun _ eq => eq ▸ free) x rfl q one hit
    · exact (h.free r mem).2 q one x inside hit

/-- The loop `k` is before the first opcode of the last script, at the place `u`. Or that
script is empty and the engine is done. The memory was `m` at the end of the script before,
at the place `w`. -/
def Goes (j k : Job) (w u : Turn) (link : Word) (ex : List (Word × Nat)) (script : List UInt8)
    (rest : List Item) (m : Memory) (t : State) : Prop :=
  (script = [] ∧ Halted j w link ex rest m t) ∨ (script ≠ [] ∧ Round k u link t)

/-- The last part of Step keeps the record of the script path. -/
theorem record_kept {tap : Word} {st : Script.ExecState}
    (spent : GoSpent j.H w.a.sp (switchWords j.pl.vm) 0 heap out)
    (own : ∀ q ∈ tapWords tap ver, GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) q.1 q.2 heap ∧
      ∀ r, r ∈ stillWords j.pl.vm ∨ r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → Apart r q)
    (same : ∀ x, w.I x ∨ J x → out x = heap x)
    (record : TapHolds j.p (fun x => w.I x ∨ J x) tap st heap ver) :
    TapHolds j.p (fun x => w.I x ∨ J x) tap st out ver := by
  cases ver with
  | base => trivial
  | witnessV0 => trivial
  | tapscript =>
    obtain ⟨even, one, two, range, flag, zero⟩ := record
    have word_ (q : Word × Nat) (mem : q ∈ tapWords tap .tapscript) :
        readLE out q.1 q.2 = readLE heap q.1 q.2 :=
      spent.read (own q mem).1.safe fun r one => Apart.reads fun x hit other =>
        switch_clear (J := Hits q) rfl (fun x inside p mem' hit' =>
          (own q mem).2 p mem' x hit' inside) x other r one hit
    exact ⟨even, (word_ _ (.head _)).trans one, (word_ _ (.tail _ (.head _))).trans two, range,
      flag, (Taproot.read_kept (fun x mem => same x mem.2) flag).trans zero⟩

/-- From the place where all cases of the end of a script meet to the last script, or to the
end of the loop. The rules `ver` for the script are the ones of the engine. For a tapscript the
record of the script path has its first values. -/
theorem begins (N : TurnCode j lib d)
    (B : Begun j w v (outer m (w.a.sp - word 248)) J new text room script rest cost m s)
    (small : j.pl.count ≤ 3) (index : v.index = j.pl.count) (count : v.count = j.pl.count)
    (few : rest.length ≤ 1000)
    (parsed : Spend.Parses script) (closed : w.st.conditions = [])
    (mode : ∀ op, Mode m j.pl op ver) (weaker : ∀ I m, extra I m → j.extra I m)
    (own : ∀ q ∈ tapWords j.pl.tap ver,
      GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) q.1 q.2 s.mem ∧
        ∀ r, r ∈ stillWords j.pl.vm ∨ r ∈ cells j.pl w.conds w.room j.ctx.sigVersion → Apart r q)
    (record : TapHolds j.p (fun x => w.I x ∨ J x) j.pl.tap
      (.initial (rest.map Item.bytes) weight) s.mem ver)
    (more : extra (fun x => w.I x ∨ J x) s.mem)
    (top : 64 ≤ w.a.top) (hold : Holding link j.pl.vm w.a.sp m)
    (rich : cost + (script.length * j.fee +
      (j.last ver c extra steady new text room script).hoard weight w.room + spare) ≤ j.H.room m) :
    Served j.p lib (fun t => GoSpent j.H w.a.sp (v.setup.rows ++ turnWords j.pl) cost m t.mem ∧
      GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) s.mem t.mem ∧
      Goes j (j.last ver c extra steady new text room script) w
        (w.start J (rest.map Item.bytes) weight spare) link v.setup.rows script rest m t) s := by
  obtain ⟨run, self, M, fresh, there, rows, items_, E⟩ := B
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have e0 : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  have user := (N.clear _ _ h.extra).needs.slices.user
  have same := M.steady.1
  obtain ⟨frame, clear⟩ := M.joined fresh
  have entry : ScriptAt j.p (fun y => w.I y ∨ J y) s.mem new j.pl.count text room script :=
    count ▸ there
  have extra1 := weaker _ _ more
  have board := (board (n := j.pl.count) (k := j.pl.count + 1) (table := new) E e0.write (by
      rw [View.last, index, count]
      exact fun q mem => List.mem_append_left [(296, 8, word rest.length)] mem)).joined frame
    (by omega) top (fun r one => switch_own (j := j.under 256) h r one)
    M.spent.grown (switch_clear rfl clear)
  have kept : Kept j.p j.H turnLayout (w.a.sp - word 248) w.g (w.a.depth - 248)
      (fun y => w.I y ∨ J y) s.mem s.mem
      (stepSaved j.pl.vm (btcdAMD64ExecuteLoopBase + word 31) (outer m (w.a.sp - word 248))) 0
      s.mem :=
    ⟨frame.callee (k := 248) (by omega) (by change 312 ≤ _; omega) (by decide), .refl,
      M.kept.holds, M.kept.inside⟩
  refine Served.block (tail (S := fun _ => (script, text, room)) (N.code _ _ extra1).step
    (N.code _ _ extra1).tables user frame (by have := N.deep; omega) kept board run self (by omega)
    (by decide) fun i le lt => by
      obtain rfl : i = j.pl.count := by omega
      exact entry) fun t T => ?_
  have total := M.spent.trans ((advance_turn (switch_advance T.spent)).wider
    (qs := v.setup.rows ++ turnWords j.pl) (fun _ => List.mem_append_right _) le_rfl)
  obtain ⟨later, items, list⟩ := h.switched M.spent.grown frame clear T.spent
  have frame1 : GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) s.mem t.mem :=
    T.spent.frame frame fun y mem r one =>
      (owned_apart (switch_own (j := j.under 256) h r one) M.spent.grown
        fun y new => switch_clear rfl clear y new r one).apart y mem
  have stack : Stacked j.p w.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows rest :=
    items rest ⟨E.holds (296, 8, word rest.length) (by simp), by
      have : 1003 ≤ j.pl.rows := h.holds.engine.wide.1
      omega, rows, items_⟩
  have scripts : readLE t.mem (j.pl.vm + 128) 8 = new ∧
      readLE t.mem (j.pl.vm + 136) 8 = word (j.pl.count + 1) :=
    ⟨list.1.trans (E.holds (128, 8, new) (by simp)),
      list.2.1.trans (count ▸ E.holds (136, 8, word (v.count + 1)) (by simp))⟩
  by_cases none : script = []
  · rw [show nextIndex (fun _ => (script, text, room)) j.pl.count (j.pl.count + 1) =
      j.pl.count + 1 from ite_eq_left ⟨Nat.lt_succ_self _, none⟩] at T
    exact .done ⟨total, frame1, .inl ⟨none, T.run,
      ⟨T.reply.1.trans (ite_eq_right (Nat.lt_irrefl _)), T.reply.2⟩, T.holding hold, h.toPrimed,
      M.free,
      ⟨_, total⟩, ⟨_, _, T.index, scripts.2, le_rfl, by omega⟩, stack⟩⟩
  rw [show nextIndex (fun _ => (script, text, room)) j.pl.count (j.pl.count + 1) = j.pl.count from
    ite_eq_right fun yes => none yes.2] at T
  have ready : Ready ((j.last ver c extra steady new text room script).under 256)
      (w.start J (rest.map Item.bytes) weight spare) t.mem := by
    have grown := total.grown.room
    have left : script.length * j.fee +
        (j.last ver c extra steady new text room script).hoard weight w.room + spare ≤
          j.H.room t.mem := by omega
    exact ⟨Primed.last (j := j.under 256) h.toPrimed M.free total frame1.rebase clear closed stack
      scripts (entry.kept fun y mem => ⟨mem, later y mem⟩) T.index T.zeros
      (T.token (Nat.lt_succ_self _)) parsed
      (fun q mem => ⟨(own q mem).1.after T.spent.grown, (own q mem).2⟩)
      (record_kept T.spent own later record) mode
      (steady _ _ _ _ more fun y mem => ⟨mem, later y mem⟩) left,
      by simpa [Turn.start, Script.ExecState.initial] using few⟩
  refine Served.block (enters (j := j.last ver c extra steady new text room script)
    (N.loop _ _ (weaker _ _ ready.extra)) user ready (by change 48 ≤ w.a.top; omega)
    (T.holding hold) T.stays T.run (T.reply.1.trans (ite_eq_left (Nat.lt_succ_self _))) T.reply.2)
    fun u ⟨round, mem⟩ => .done ⟨by rw [mem]; exact total, by rw [mem]; exact frame1,
      .inr ⟨none, round⟩⟩

end BtcLean.Impl.ISA.X86.WitnessTurn
