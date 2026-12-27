import BtcLean.Impl.ISA.X86.LegacyModes
import BtcLean.Impl.ISA.X86.MultisigHold

/-!
  # The walk of btcd's opcodeCheckMultiSig holds a signature on x86-64

  The hash type is the last byte of the signature. The marks in the record say
  whether an earlier pass has parsed the signature.

  Checked claims:
  * From the loaded pair every run reaches the place that belongs to the marks,
    with the pair and the hash type in the frame.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Turn)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state after the walk has saved a pair. -/
structure Holding (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (flags : Script.Flags) (start first : Memory) (t : Taken) (cost i j : Nat)
    (rec : Word) (key sig : Item) (method : UInt8) (s : State) : Prop where
  /-- The place depends on the marks of the record. -/
  run : Runs (if readLE s.mem (rec + 25) 1 = 0 then here + 2469 else
    if readLE s.mem (rec + 24) 1 = 0 then here + 2217 else here + 2893) sp c.thread s
  /-- The tables and the counters. -/
  counters : Counters c t i (c.keys.length - j) s.regs
  /-- The number of used keys, with this one not counted. -/
  used : s.regs 7 = word j
  /-- The record of the signature. -/
  record : s.regs 2 = rec
  /-- The length and the capacity of the signature without its hash type. -/
  size : s.regs 9 = word (sig.bytes.length - 1) ∧ s.regs 6 = word sig.cap
  /-- The address of the key. -/
  pointer : s.regs 10 = key.ptr
  /-- The memory. -/
  memory : Walked p H I sp depth c flags start first t cost
    (holdWords c t i j key sig (Legacy.kindOf method)) s.mem

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {C : Word → Prop} {sp rec : Word}
  {depth : Nat} {c : Call} {cur : Cursor} {index i j cost : Nat} {flags : Script.Flags}
  {script : List UInt8} {start first : Memory} {t : Taken} {key sig : Item} {s : State}
  {method : UInt8}

/-- A key of the call is an item of the stack. -/
theorem Env.key_at (env : Env p I c cur index flags script start C)
    (turn : Turn c t.recs i j rec key sig) : key.At p I start :=
  env.items key (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_left _ turn.key_mem))))

/-- A signature of the call is an item of the stack. -/
theorem Env.sig_at (env : Env p I c cur index flags script start C)
    (turn : Turn c t.recs i j rec key sig) : sig.At p I start :=
  env.items sig (List.mem_cons_of_mem _ (List.mem_append_left _ turn.sig_mem))

/-- From the loaded pair to the end of the test. -/
theorem Loaded.hold (at_ : Loaded p H I sp depth c flags start first t cost i j rec key sig s)
    (env : Env p I c cur index flags script start C)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (turn : Turn c t.recs i j rec key sig) (last : sig.bytes.getLast? = some method) :
    CheckedArrives p s (Holding p H I sp depth c flags start first t cost i j rec key sig
      method) := by
  obtain ⟨run, regs, r7, r2, r9, ⟨r10, r0, r6⟩, h⟩ := at_
  have some' : sig.bytes.length ≠ 0 := fun none => by
    rw [List.length_eq_zero_iff.mp none] at last
    cases last
  rw [ite_eq_right some'] at run
  have sigAt := env.sig_at turn
  have f := h.paused.frame
  have record := h.record (List.mem_of_getElem? turn.record)
  have held := h.tables.held i rec sig turn.record turn.sig
  have byte : s.mem (sig.ptr + word (sig.bytes.length - 1)) = method.toBitVec := by
    have lt : sig.bytes.length - 1 < sig.bytes.length := by omega
    rw [List.getLast?_eq_getElem?] at last
    obtain ⟨_, value⟩ := List.getElem?_eq_some_iff.mp last
    exact (f.same _ (sigAt.1.2 _ lt).2).trans ((sigAt.2.1 _ lt).trans (congrArg _ value))
  refine arrives_mono (holdPair (kind := Legacy.kindOf method) h.paused.begin code user run r2 r9
    r10 r0 r6 (.owned record) held.slice (seen_source f sigAt.1) some' (by
      rw [byte]
      simp)) fun u ⟨⟨run, same, u2, u9, u6, u10⟩, k⟩ => ?_
  have mark (off : Nat) (fits : off + 1 ≤ 32) :
      readLE u.mem (rec + BitVec.ofNat 64 off) 1 = readLE s.mem (rec + BitVec.ofNat 64 off) 1 :=
    k.load (.owned record) off 1 fits
  have m25 : readLE u.mem (rec + 25) 1 = _ := mark 25 (by decide)
  have m24 : readLE u.mem (rec + 24) 1 = _ := mark 24 (by decide)
  exact {
    run := by
      rw [m25, m24]
      exact run
    counters := ⟨(same 1 (by decide)).trans regs.left, (same 8 (by decide)).trans regs.more,
      (same 3 (by decide)).trans regs.index, (same 11 (by decide)).trans regs.count,
      (same 12 (by decide)).trans regs.sigs, (same 13 (by decide)).trans regs.total,
      (same 15 (by decide)).trans regs.keys⟩
    used := (same 7 (by decide)).trans r7
    record := u2
    size := ⟨u9, u6⟩
    pointer := u10
    memory := h.finish k }

end BtcLean.Impl.ISA.X86.Multisig
