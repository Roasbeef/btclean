import BtcLean.Impl.ISA.MultisigFinalCode
import BtcLean.Impl.ISA.X86.MultisigTaking

/-!
  # btcd's x86-64 opcodeCheckMultiSig from its entry to the first loop

  The opcode takes the number of keys from the stack, counts the keys as
  operations and gets a table for them. A single key fits a buffer in the
  frame, and otherwise the runtime allocates the table.

  Checked claims:
  * Every run from the entry reaches the first loop with an empty table.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call count_word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (decode)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {sp : Word}
  {depth index fee hashFee checkFee : Nat} {c : Call} {cur : Cursor} {flags : Script.Flags}
  {script : List UInt8} {start first : Memory} {s : State}

/-- From the entry to the start of the first loop. -/
theorem Paused.opened (h : Paused p H I sp depth c start first (c.below + c.items.length) c.ops 0
      [(592, 8, c.back)] s.mem)
    (env : Env p I c cur index flags script start)
    (needs : Needs p lib H depth fee hashFee checkFee I start)
    (total : decode c.total.bytes = c.keys.length ∧ c.total.bytes.length ≤ 4)
    (run : Runs here (sp + word 592) c.thread s) (at_ : s.regs 6 = c.vm)
    (room : H.charge (24 * c.keys.length) ≤ H.room first) :
    Served p lib (fun t => ∃ keys, Taking p H I sp depth c start first keys
        (H.charge (24 * c.keys.length)) 0 t ∧
      DisjointRead keys (24 * c.keys.length) (sp + word 504) 32) s := by
  have limit := env.counts
  have user := needs.user
  have code := needs.code
  have size := c.items_length
  -- The prologue.
  refine .block (Multisig.begin h.stage.kept code user env needs.deep run at_)
    fun t ⟨m, k, enters, t0⟩ => ?_
  have h1 := h.turn k
  rw [show c.below + c.items.length = c.below + (c.sigs.length + c.keys.length + 2) + 1 by omega]
    at h1
  -- PopInt returns the number of keys.
  refine .block (h1.number env needs enters (of_decide_eq_true rfl) t0 c.item_total total.2
    (of_decide_eq_true rfl)) fun u ⟨⟨run, u0, u3⟩, h2, _⟩ => ?_
  rw [count_word total.1] at u0
  -- The opcode counts the keys.
  refine .block (h2.countKeys code user run u0 u3 limit.1 env.ops) fun v ⟨run, v1, v2, h3⟩ => ?_
  have height : c.below + (c.sigs.length + c.keys.length + 2) =
      c.below + (c.sigs.length + 2 + (c.keys.length - 0)) := by omega
  rw [height] at h3
  by_cases few : c.keys.length ≤ 1
  · refine .block (keysHere h3.stage.kept code user run v1 v2 few) fun w ⟨run, regs, k⟩ => ?_
    have h4 := (h3.turn k).weaken (more := H.charge (24 * c.keys.length)) (Nat.zero_le _)
    exact .done ⟨sp + word 536, ⟨run, regs, h4, h4.buffer env (by decide) (by omega) rfl,
      .inr ⟨536, rfl, by omega⟩, fun j x no => absurd no (Nat.not_lt_zero _), Nat.zero_le _⟩,
      Segwit.gap_disjoint (by omega) (by omega) (by decide)⟩
  refine .block (keysAsk h3.stage.kept code user needs.deep run v1 (by omega) (by omega))
    fun w ⟨m, k, enters, w0, w3, w1⟩ => ?_
  have h4 := h3.turn k
  have used := h4.grown.room
  obtain ⟨d, fits, slices⟩ := needs.slices
  refine h4.stage.kept.slice (k := .slice) slices enters needs.make fits (of_decide_eq_true rfl)
    (needs.rows _ (.head _)) w0 (len := 0) w3 w1 (Nat.zero_le _) (by omega)
    (by change 0 + H.charge (24 * c.keys.length) ≤ _; omega) (of_decide_eq_true rfl) (by decide)
    fun x run k _ fresh => ?_
  change Fresh p H (x.regs 0) (24 * c.keys.length) _ _ at fresh
  refine .block (keysMade k code user run) fun y ⟨run, regs, same⟩ => ?_
  have h5 := h4.turn k
  rw [← same] at h5
  have block := h4.fresh env fresh (by omega)
  refine .done ⟨x.regs 0, ⟨run, regs, h5.weaken ?_, same ▸ block,
    .inl (fresh.before h4.grown).free, fun j x no => absurd no (Nat.not_lt_zero _),
    Nat.zero_le _⟩, ?_⟩
  · change 0 + 0 + 0 + (0 + H.charge (24 * c.keys.length)) ≤ _
    omega
  have low : 504 + 32 ≤ layout.top := by decide
  exact GoHeap.free_apart fresh.free
    ((h4.frame.slot (off := 504) (k := 32) low).mono fun _ safe => safe.live)

end BtcLean.Impl.ISA.X86.Multisig
