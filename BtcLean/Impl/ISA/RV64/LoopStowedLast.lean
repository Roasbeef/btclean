import BtcLean.Impl.ISA.RV64.LoopBegins
import BtcLean.Impl.ISA.RV64.LoopFreedKept
import BtcLean.Impl.ISA.RV64.LoopStowed

/-!
  # The last part of Step after a long witness on RV64

  Checked claims:
  * The table of the main stack belongs to the loop, and it is apart from its other words.
  * The frames and the inputs are in place for the last part of Step.
  * The last part of Step keeps the main stack and its header.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {w : Turn} {m heap out : Memory} {link back arr text main : Word}
  {capacity cost cap rows : Nat} {J : Word → Prop} {script : List UInt8} {rest : List Item}
  {S : Scripts} {q : Word × Nat}

/-- The words of the last part of Step are parts of words outside the main stack. -/
theorem last_inside {conds : Word} {room : Nat} (one : q ∈ lastWords j.pl.vm) :
    ∃ r, (r ∈ stillWords j.pl.vm ∨ r ∈ restCells j.pl conds room) ∧ Part q r := by
  simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · refine ⟨(j.pl.vm + 128, 40), .inl (.head _), ?_⟩
    have part := Part.at_ (s := (j.pl.vm + 128, 40)) 24 8 (show 24 + 8 ≤ 40 by decide)
    rwa [BitVec.add_assoc] at part
  · exact ⟨_, .inr (by simp [restCells, openWords]), .refl⟩
  · exact ⟨(j.pl.vm + 176, 112), .inl (.tail _ (.head _)), Part.head (by decide)⟩

/-- They do not meet the header of the main stack. -/
theorem last_header (small : j.pl.vm.toNat + 440 ≤ 2 ^ 64) (one : q ∈ lastWords j.pl.vm) :
    Apart (j.pl.vm + 288, 24) q := by
  simp only [lastWords, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl
  · exact field_apart small 288 24 152 8 (by decide) (by decide)
  · exact field_apart small 288 24 168 8 (by decide) (by decide)
  · exact field_apart small 288 24 176 88 (by decide) (by decide)

namespace Stowed

/-- The table belongs to the loop, and it is apart from the other words of the loop. -/
theorem table (Y : Stowed j w back link capacity cost J arr text cap script rest main rows m heap) :
    GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) main (24 * rows) heap ∧
      ∀ q, q ∈ stillWords j.pl.vm ∨ q ∈ restCells j.pl w.conds w.room →
        Apart q (main, 24 * rows) := by
  have old := Y.ready
  have join {o : Word} {n : Nat} (own : GoOwned j.p j.H w.a w.I o n heap)
      (away : ∀ x, J x → ¬Hits (o, n) x) : GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) o n heap :=
    { own with apart := fun x mem => mem.elim (own.apart x) fun new => Nat.not_lt.mp (away x new) }
  rcases Y.place with ⟨rfl, rfl⟩ | made
  · exact ⟨join ((old.holds.owned _ (List.mem_of_getElem? (i := 5) rfl)).after Y.spent.grown)
      Y.apart, old.main_apart⟩
  · refine ⟨join (made.owned old.frame) Y.apart, old.fresh_apart fun x hit => ?_⟩
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact made.free i lt

/-- The inputs outside of the header have not changed, and the frame is in place. -/
theorem kept (Y : Stowed j w back link capacity cost J arr text cap script rest main rows m heap)
    (E : Extra j w (spareRows j.pl capacity) m) (F : Freed j w) :
    (∀ x, headless j.pl.vm w.I x → heap x = m x) ∧
      GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) heap heap ∧
      j.extra (headless j.pl.vm w.I) heap := by
  obtain ⟨same, frame, -, -⟩ := Y.ready.spread_header E F.guard Y.spent
  exact ⟨same, frame.protect (fun x new => (Y.off x new).1) fun x new => (Y.off x new).2,
    j.steady _ _ _ _ (F.extra _ _ Y.ready.extra) fun x mem => ⟨mem, same x mem⟩⟩

/-- The frames for the last part of Step. -/
theorem frames (Y : Stowed j w back link capacity cost J arr text cap script rest main rows m heap)
    (E : Extra j w (spareRows j.pl capacity) m) (F : Freed j w)
    (code : ∀ I m, j.extra I m → StepCode j.p I m) (top : 40 ≤ w.a.top) :
    Frames j.p j.H w.a w.g (fun x => w.I x ∨ J x) j.pl.vm heap := by
  obtain ⟨-, frame, extra⟩ := Y.kept E F
  have now := code (fun x => w.I x ∨ J x) heap
    (j.steady _ _ _ _ extra fun x mem => ⟨.inl mem.1, rfl⟩)
  have old := Y.ready
  have e : Engine j.p w.I j.ctx j.pl m := old.holds.engine
  exact ⟨frame, ⟨by have : j.need + 256 ≤ w.a.depth := old.area.1; omega, top⟩, now.step,
    now.barrier, ⟨e.read, e.write, e.lined.1⟩, old.holds.engine_off old.frame⟩

/-- The loop owns the words of the last part of Step. -/
theorem own (Y : Stowed j w back link capacity cost J arr text cap script rest main rows m heap) :
    ∀ q ∈ lastWords j.pl.vm, GoOwned j.p j.H w.a (fun x => w.I x ∨ J x) q.1 q.2 heap :=
  fun q mem => { (Y.ready.last_own q mem).after Y.spent.grown with
    apart := fun x one => one.elim ((Y.ready.last_own q mem).apart x) fun new =>
      Nat.le_of_not_lt (last_clear Y.clear x new q mem) }

/-- The last part of Step keeps the inputs, the main stack and its header. -/
theorem later (Y : Stowed j w back link capacity cost J arr text cap script rest main rows m heap)
    (E : Extra j w (spareRows j.pl capacity) m) (F : Freed j w)
    (last : GoSpent j.H w.a.sp (lastWords j.pl.vm) 0 heap out) :
    (∀ x, w.I x ∨ J x → out x = heap x) ∧
      GoFrame j.p j.H w.a w.g (fun x => w.I x ∨ J x) out out ∧
      Stacked j.p (headless j.pl.vm w.I) out (j.pl.vm + 296) main rows rest ∧
      readLE out (j.pl.vm + 288) 8 = main ∧ readLE out (j.pl.vm + 304) 8 = word rows := by
  obtain ⟨-, frame, -⟩ := Y.kept E F
  obtain ⟨owned, away⟩ := Y.table
  have small := Y.ready.holds.engine.read.1
  have spare : ∀ x, w.I x ∨ J x → Outside (lastWords j.pl.vm) x := fun x mem q one =>
    (Y.own q one).apart x mem
  have same : ∀ x, w.I x ∨ J x → out x = heap x := fun x mem =>
    last.kept x (frame.safe x mem) (spare x mem)
  have header : ∀ x, Hits (j.pl.vm + 288, 24) x → out x = heap x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    exact last.kept _ ((Y.ready.header_owned.safe.2 i lt).grown Y.spent.grown) fun q one =>
      Nat.le_of_not_lt (last_header small one _ hit)
  have part (k : Nat) (fits : k + 8 ≤ 24) :
      readLE out (j.pl.vm + (288 + word k)) 8 = readLE heap (j.pl.vm + (288 + word k)) 8 := by
    rw [← BitVec.add_assoc]
    exact read_part header Y.ready.header_owned.read.1 fits
  refine ⟨same, (last.frame frame spare).rebase, stacked_kept Y.stack (fun x mem =>
    ⟨mem, same x (.inl mem.1)⟩) (part 8 (by decide)) (fun x hit => ?_) owned.read.1,
    (part 0 (by decide)).trans Y.header.1, (part 16 (by decide)).trans Y.header.2⟩
  obtain ⟨i, lt, rfl⟩ := hit.offset
  refine last.kept _ (owned.safe.2 i lt) fun q one => Nat.le_of_not_lt fun other => ?_
  obtain ⟨r, mem, inner⟩ := last_inside (conds := w.conds) (room := w.room) one
  exact away r mem _ (inner _ other) hit

end Stowed

end BtcLean.Impl.ISA.RV64.Loop
