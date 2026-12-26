import BtcLean.Impl.ISA.GoFewer
import BtcLean.Impl.ISA.LoopCounted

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
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What an opcode finds besides the contract of the loop if the stack has more items than the
limit. The inputs `J` do not contain the header of the main stack. -/
structure Crammed (j : Job) (v : Visit) (J : Word → Prop) (m : Memory) : Prop where
  /-- These are fewer inputs. -/
  less : ∀ x, J x → v.I x
  /-- They contain the bound of the stack in the goroutine. -/
  guard : Span J (v.g + 16) 8
  /-- The opcode may write the header. -/
  header : GoOwned j.p j.H v.a J (j.pl.vm + 288) 24 m
  /-- The other premises of the proofs hold for these inputs. -/
  extra : j.extra J m
  /-- The bytes of the items are inputs. -/
  stack : ∃ items, v.st.stack = items.map Item.bytes ∧
    Stacked j.p J m (j.pl.vm + 296) j.pl.main j.pl.rows items
  /-- The stack has more items than the limit. -/
  many : 1000 < v.st.stack.length
  /-- The table is not shorter than a new one, and one of twice the size still has a 32-bit number
  of rows. -/
  size : 1003 ≤ j.pl.rows ∧ j.pl.rows < 2 ^ 30
  /-- It is the first opcode, so the altstack is empty and no conditional is open. -/
  fresh : v.st.altStack = [] ∧ v.st.conditions = []

variable {j : Job} {v : Visit} {J : Word → Prop} {m heap : Memory} {k : Nat}

/-- The premises survive if the inputs, the depth and the rows keep their values. -/
theorem Crammed.kept (c : Crammed j v J m) (grown : j.H.Grown 0 m heap)
    (same : ∀ x, v.I x → heap x = m x)
    (depth : readLE heap (j.pl.vm + 296) 8 = readLE m (j.pl.vm + 296) 8)
    (rows : ∀ x, Hits (j.pl.main, 24 * j.pl.rows) x → heap x = m x)
    (fits : j.pl.main.toNat + 24 * j.pl.rows ≤ 2 ^ 64) : Crammed j v J heap := by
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

end BtcLean.Impl.ISA.Loop
