import BtcLean.Impl.ISA.RV64.EvalNopFrame
import BtcLean.Impl.ISA.RV64.EvalPositive

/-!
  # The Core RV64 stack and dispatch data for OP_NOP

  The table, inverse of three and main stack header are present
  at interpreter entry. Neither the interpreter nor the nested
  token reader may overwrite them.

  Checked claims:
  * The header and constants needed at the OP_NOP handler follow
    from the original memory and the frame invariant.
  * With an empty alternate stack and a legal main stack, OP_NOP
    preserves the loop invariant at the next byte.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Numeric (SeparateData fieldAfterRead mappedAfterRead)

set_option maxRecDepth 65536

variable {base sp data stop canary guard : Word} {r : Nat → Word}
  {m saved : Memory} {p : Permissions} {pos count : Nat} {t : State}

/-- The original dispatch and stack data for a sequence of active OP_NOPs.
The main stack may contain up to 1000 elements. -/
structure NopInputs (p : Permissions) (m : Memory) (r : Nat → Word) (base sp : Word) : Prop where
  /-- The pinned dispatch table is loaded relative to the interpreter. -/
  table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m
  /-- The OP_NOP displacement is readable. -/
  read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4
  /-- The table survives initialization and both stack frames. -/
  tableSafe : SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size ∧
    DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size
  /-- The stack counter uses the linked inverse of three. -/
  inverse : Text.Mapped (base + 460 + 0x2ab2ac#64) coreRV64InverseThree m
  /-- The counter may read that word. -/
  invRead : DataAccess p.readable (base + 460 + 0x2ab2ac#64) 8
  /-- The word survives initialization and both stack frames. -/
  invSafe : SeparateData r sp (base + 460 + 0x2ab2ac#64) coreRV64InverseThree.size ∧
    DisjointRead (sp + -112) 112 (base + 460 + 0x2ab2ac#64) coreRV64InverseThree.size
  /-- The three vector pointers are readable. -/
  stack : Span p.readable (r 10) 24
  /-- The stack header supports aligned pointer reads. -/
  aligned : (r 10).toNat % 8 = 0
  /-- The stack header survives initialization and both stack frames. -/
  stackSafe : SeparateData r sp (r 10) 24 ∧ DisjointRead (sp + -112) 112 (r 10) 24
  /-- The byte distance represents a main stack of at most 1000 elements. -/
  depth : ∃ a n, n ≤ 1000 ∧ readLE m (r 10) 8 = a ∧ readLE m (r 10 + 8) 8 = a + word (24 * n)

/-- The linked OP_NOP step advances both counters and preserves the
mask for the next opcode. -/
theorem repeatNopKeeping (env : NopInputs p m r base sp)
    (safe : DisjointRead sp 1744 base coreRV64EvalScript.size)
    (write : Span p.writable sp 1744)
    (decoded : DecodedAt base sp data stop pos count 97 r t)
    (frame : AfterRead r m t.mem sp) (exit : ExitFrame p saved t.mem base sp guard canary r)
    (room : count < 201) (small : pos < 10000) (more : (data + 1).toNat < stop.toNat) :
    CheckedArrives p t (fun u =>
      Waiting base sp (data + 1) stop (pos + 1) (count + 1) r u ∧
      AfterRead r m u.mem sp ∧ readLE u.mem (sp + 64) 8 = readLE t.mem (sp + 64) 8 ∧
      ExitFrame p saved u.mem base sp guard canary r) := by
  obtain ⟨pc, rs, heap⟩ := t
  have current := decoded
  obtain ⟨addr, live, ok, ver, index, active, last, _, _, old, _, cursor, op, vec⟩ := decoded
  dsimp only at addr live ok ver index active last old cursor op vec frame exit
  subst pc
  have top := live.1
  have stack := live.2.2.2.1
  have table := mappedAfterRead frame env.tableSafe.2 env.tableSafe.1 env.table
  have inv := mappedAfterRead frame env.invSafe.2 env.invSafe.1 env.inverse
  have field := fieldAfterRead frame env.stackSafe.2 env.stackSafe.1
  obtain ⟨a, n, depth, start, finish⟩ := env.depth
  have first : readLE heap (r 10) 8 = a := by
    exact Eq.trans (by simpa using field 0 8 (by decide)) start
  obtain ⟨u, run, next, mem, position, kept⟩ :=
    nopNext (r := rs) (n := n) (k := 0) (a := a) (b := 0) exit.image exit.exec
      (top.symm ▸ safe) table (top.symm ▸ env.tableSafe.1.1) env.read
      (top.symm ▸ exit.access) (top.symm ▸ write) (top.symm ▸ exit.aligned) ok ver active
      (by
        have endPtr := vec.2.1
        rw [BitVec.add_assoc] at endPtr
        rw [top, vec.1, show readLE heap (sp + 320) 8 = 0 from endPtr]
        decide)
      (top.symm ▸ op) (top.symm ▸ old) room
      (stack.symm ▸ env.stack) (stack.symm ▸ env.aligned)
      (by rw [top, stack]; exact env.stackSafe.1.1) inv (top.symm ▸ env.invSafe.1.1)
      env.invRead (stack.symm ▸ first)
      (by rw [stack]; exact (field 8 8 (by decide)).trans finish)
      (top.symm ▸ exit.alt) (by rw [top]; exact exit.last) (by omega)
      (by rw [top, cursor, last]; exact more) index small
  refine ⟨u, run, waitingAfterNop current exit next mem position kept, ?_, ?_, ?_⟩
  · rw [mem, top]
    exact frame.charge count
  · rw [mem, top, charged, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
  · rw [mem, top]
    exact exit.charge safe count

/-- At a successful OP_NOP read with room to charge and another byte
remaining, the linked code establishes the invariant at the next cursor. -/
theorem repeatNop (env : NopInputs p m r base sp)
    (safe : DisjointRead sp 1744 base coreRV64EvalScript.size)
    (write : Span p.writable sp 1744)
    (decoded : DecodedAt base sp data stop pos count 97 r t)
    (frame : AfterRead r m t.mem sp) (exit : ExitFrame p saved t.mem base sp guard canary r)
    (room : count < 201) (small : pos < 10000) (more : (data + 1).toNat < stop.toNat) :
    CheckedArrives p t (fun u =>
      Waiting base sp (data + 1) stop (pos + 1) (count + 1) r u ∧
      AfterRead r m u.mem sp ∧ ExitFrame p saved u.mem base sp guard canary r) := by
  obtain ⟨u, run, waiting, after, _, out⟩ :=
    repeatNopKeeping env safe write decoded frame exit room small more
  exact ⟨u, run, waiting, after, out⟩

end BtcLean.Impl.ISA.RV64.Eval
