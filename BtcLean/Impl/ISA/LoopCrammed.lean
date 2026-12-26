import BtcLean.Impl.ISA.GoFewer
import BtcLean.Impl.ISA.LoopCounted
import BtcLean.Impl.ISA.LoopFetch

/-!
  # The first opcode of a script with more than 1,000 items

  A witness script can start with more items than the rule allows after an
  opcode. If the first opcode is a push and the table of the main stack is full,
  the table moves, and the header of the stack changes. So the header cannot be
  an input of the proofs in this case. This module states the premises with
  fewer inputs, for any architecture.

  Checked claims:
  * The premises survive stores to the stack area, the count of the opcode and
    the change to a lower stack area.
  * They hold for executeOpcode if they hold at the entry of Step.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState Token)

/-- What a function finds besides the contract of the loop if the stack has more items than the
limit. The function has the stack area `a`, the goroutine `g` and the inputs `I`, and the rule is
in the state `st`. The inputs `J` do not contain the header of the main stack. -/
structure Packed (j : Job) (a : StackArea) (g : Word) (I : Word → Prop) (st : ExecState)
    (J : Word → Prop) (m : Memory) : Prop where
  /-- These are fewer inputs. -/
  less : ∀ x, J x → I x
  /-- They contain the bound of the stack in the goroutine. -/
  guard : Span J (g + 16) 8
  /-- The function may write the header. -/
  header : GoOwned j.p j.H a J (j.pl.vm + 288) 24 m
  /-- The other premises of the proofs hold for these inputs. -/
  extra : j.extra J m
  /-- The bytes of the items are inputs. -/
  stack : ∃ items, st.stack = items.map Item.bytes ∧
    Stacked j.p J m (j.pl.vm + 296) j.pl.main j.pl.rows items
  /-- The stack has more items than the limit. -/
  many : 1000 < st.stack.length
  /-- The table is not shorter than a new one, and one of twice the size still has a 32-bit number
  of rows. -/
  size : 1003 ≤ j.pl.rows ∧ j.pl.rows < 2 ^ 30
  /-- It is the first opcode, so the altstack is empty and no conditional is open. -/
  fresh : st.altStack = [] ∧ st.conditions = []

/-- The same at the entry of an opcode function. -/
abbrev Crammed (j : Job) (v : Visit) (J : Word → Prop) (m : Memory) : Prop :=
  Packed j v.a v.g v.I v.st J m

variable {j : Job} {v : Visit} {w : Turn} {a : StackArea} {g : Word} {I J : Word → Prop}
  {st : ExecState} {m heap : Memory} {k : Nat} {t : Token}

/-- The premises survive if the inputs, the depth and the rows keep their values. -/
theorem Packed.kept (c : Packed j a g I st J m) (grown : j.H.Grown 0 m heap)
    (same : ∀ x, I x → heap x = m x)
    (depth : readLE heap (j.pl.vm + 296) 8 = readLE m (j.pl.vm + 296) 8)
    (rows : ∀ x, Hits (j.pl.main, 24 * j.pl.rows) x → heap x = m x)
    (fits : j.pl.main.toNat + 24 * j.pl.rows ≤ 2 ^ 64) : Packed j a g I st J heap := by
  obtain ⟨items, eq, stack⟩ := c.stack
  have keep : ∀ x, J x → J x ∧ heap x = m x := fun x mem => ⟨mem, same x (c.less x mem)⟩
  exact { c with
    header := c.header.after grown
    extra := j.steady _ _ _ _ c.extra keep
    stack := ⟨items, eq, stacked_kept stack keep depth rows fits⟩ }

/-- The depth of the main stack is a cell of the loop. -/
theorem depth_cell {pl : Place} {conds : Word} {room : Nat} {version : Script.SigVersion} :
    (pl.vm + 296, 8) ∈ cells pl conds room version := by simp [cells, openWords]

/-- Its table is one, too. -/
theorem table_cell {pl : Place} {conds : Word} {room : Nat} {version : Script.SigVersion} :
    (pl.main, 24 * pl.rows) ∈ cells pl conds room version := by simp [cells, openWords]

/-- The premises survive stores to the stack area. -/
theorem Crammed.touch (c : Crammed j v J m) (f : GoFrame j.p j.H v.a v.g v.I m m)
    (h : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room v.st m)
    (same : ∀ x, v.a.Off x → heap x = m x) : Crammed j v J heap := by
  have keep {r : Word × Nat} (mem : r ∈ cells j.pl v.conds v.room j.ctx.sigVersion) (x : Word)
      (hit : Hits r x) : heap x = m x := by
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact same _ ((h.owned r mem).off.2 o lt)
  exact c.kept (area_grown f.held same) (fun x mem => same x (f.off x mem))
    (read_first (keep depth_cell) (h.owned _ depth_cell).read.1 le_rfl) (keep table_cell)
    (h.owned _ table_cell).read.1

/-- The premises hold after the opcode is counted. -/
theorem Crammed.counted (c : Crammed j v J m) (h : Decoded j v m) :
    Crammed j (v.counted j.ctx) J (countStore j v m) := by
  obtain ⟨spent, calm, keep, _⟩ := h.holds.touched h.frame h.area.2.ge [4]
    (fun r mem => ⟨4, by simp, by rw [List.mem_singleton.mp mem]; rfl⟩)
    (countStore_changes (j := j) (v := v))
  have d := c.kept spent.grown (fun x mem => (calm.1 x mem).2)
    (read_first (keep 1 _ rfl (by decide)) (h.holds.owned _ depth_cell).read.1 le_rfl)
    (keep 5 _ rfl (by decide)) (h.holds.owned _ table_cell).read.1
  exact { d with }

/-- The premises at the entry of a function that the caller calls `k` bytes lower. -/
theorem Crammed.lower (c : Crammed j v J m) (h : Poised (j.under k) v m)
    (same : ∀ x, v.a.Off x → heap x = m x) : Crammed j (v.lower k) J heap := by
  have now := c.touch h.frame h.holds same
  have deep : j.need + k ≤ v.a.depth := h.area.1
  have top := h.area.2
  exact { now with
    header := now.header.callee ((h.touch same).frame.fewer c.less c.guard) (by omega)
      (by omega) }

/-- A cell of the loop keeps its bytes while Step reads the next opcode. -/
theorem cell_between (h : Primed (j.under k) w m)
    (spent : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 m heap) {q : Word × Nat}
    (mem : q ∈ cells j.pl w.conds w.room j.ctx.sigVersion) : ∀ x, Hits q x → heap x = m x := by
  intro x hit
  have own := h.holds.owned q mem
  have away := h.holds.clear
  obtain ⟨i, lt, eq⟩ := hit.offset
  refine spent.kept x (eq ▸ own.safe.2 i lt) (outside_steps (h.frame.held.off_high
    (eq ▸ own.off.2 i lt) (by have := h.area.2; omega)) (fun one => ?_) fun two => ?_)
  · exact away (j.pl.vm + 128, 40) (.head _) q mem x (index_hits one) hit
  · exact away (j.pl.vm + 176, 112) (.tail _ (.head _)) q mem x
      (Nat.lt_of_lt_of_le two (show 88 ≤ 112 by decide)) hit

/-- Step has read the next opcode and calls executeOpcode `k` bytes below its entry. -/
theorem Packed.fetched (c : Packed j w.a w.g w.I w.st J m) (h : Primed (j.under k) w m)
    (large : 48 ≤ k) (spent : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 m heap) :
    Crammed j (w.fetched j k t) J heap := by
  have deep : j.need + k ≤ w.a.depth := h.area.1
  obtain ⟨same, _, frame, _⟩ := h.holds.between h.frame h.area.2 spent
  have d := c.kept spent.grown same
    (read_first (cell_between h spent depth_cell) (h.holds.owned _ depth_cell).read.1 le_rfl)
    (cell_between h spent table_cell) (h.holds.owned _ table_cell).read.1
  exact { d with
    header := d.header.callee (frame.fewer c.less c.guard)
      (show k + (w.a.depth - k) ≤ w.a.depth by omega) (show 48 ≤ k + w.a.top by omega) }

end BtcLean.Impl.ISA.Loop
