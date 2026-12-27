import BtcLean.Impl.ISA.X86.ModelDesk
import BtcLean.Impl.ISA.X86.MultisigOpcode
import BtcLean.Impl.ISA.X86.OpCheckSigImageNow

/-!
  # The assumptions about btcd's x86-64 opcodeCheckMultiSig can be met

  The theorem about the opcode assumes facts about the caller, the engine, the
  linked program, the Go runtime and the library functions. If two of them
  contradicted each other, the theorem would say nothing. This module gives a
  state, a runtime and a library that meet all of them at once.

  Checked claims:
  * The example meets all assumptions for every transaction of at most 1 MiB of
    scripts, every index, every script, every position after a separator and
    all operands within the limits of Script.
  * So the opcode returns the answer of the Script rule on the example, without
    any further assumption about the machine.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Script (SpendContext)
open BtcLean.Script.ScriptNum (decode)
open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item Seen Signs)
open BtcLean.Impl.ISA.Multisig.Scene (scene Laid engineWord engine_word engine_part
  row_at item_at header_same)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Multisig (Env)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting Fixed)

variable {body : TxBody} {i depth k n : Nat} {input : TxIn} {sig pk : List UInt8} {c : Call}
  {cur : Cursor} {flags : Script.Flags} {a x : Word} {ctx : SpendContext} {script : List UInt8}
  {sigs : List (List UInt8)} {m : Memory}

/-- The words of the engine in the example. -/
private theorem engine_at (laid : Laid c cur) (few : k < 61) :
    readLE (called body i input sig pk c cur flags) (c.vm + BitVec.ofNat 64 (8 * k)) 8 =
      engineWord (start body i input sig pk) 0x2000 c cur flags i pk.length k := by
  refine (called_read ?_).trans (engine_word laid few)
  rw [laid.vm, Multisig.Scene.spot_add, Nat.zero_add]
  have at_ := Multisig.Scene.spot_nat (o := 8 * k) (by omega)
  refine interval (by omega) fun x lo hi => ⟨by omega, fun mine => ?_⟩
  have := records mine
  omega

/-- The low part of such a word. -/
private theorem engine_low (laid : Laid c cur) (few : k < 61) (le : n ≤ 8) :
    readLE (called body i input sig pk c cur flags) (c.vm + BitVec.ofNat 64 (8 * k)) n =
      engineWord (start body i input sig pk) 0x2000 c cur flags i pk.length k &&&
        BitVec.ofNat 64 (2 ^ (8 * n) - 1) := by
  refine (called_read ?_).trans (engine_part laid few le)
  rw [laid.vm, Multisig.Scene.spot_add, Nat.zero_add]
  have at_ := Multisig.Scene.spot_nat (o := 8 * k) (by omega)
  refine interval (by omega) fun x lo hi => ⟨by omega, fun mine => ?_⟩
  have := records mine
  omega

/-- The transaction in the engine is the one of the example. -/
private theorem transaction (l : Fits body i input sig pk) (laid : Laid c cur) :
    Spend.TxRead.Spans (Seen permissions given) (called body i input sig pk c cur flags)
        (c.vm + 8) ∧
      Spend.TxRead.Sized (called body i input sig pk c cur flags) (c.vm + 8) ∧
      Spend.TxRead.body (called body i input sig pk c cur flags) (c.vm + 8) = body := by
  have seen := l.complete
  have spans : Spend.TxRead.Spans (Fixed permissions live old) (start body i input sig pk)
      0x2000 := by
    refine seen.spans ?_ (fixed (.inl (by decide))) fun x mine => ?_
    · have := (List.getElem?_eq_getElem seen.valid).symm.trans l.selected
      rw [Option.some.inj this, l.script]
      exact l.sigSmall
    unfold Spend.TxFixture.Held at mine
    have low : Low x 1 := by unfold Low; omega
    simpa using (fixed low).2 0 (by decide)
  have sized : Spend.TxRead.Sized (start body i input sig pk) 0x2000 :=
    ⟨seen.full, by rw [Spend.TxRead.readBody seen]; exact l.bounds.short⟩
  have same (x : Word) (h : Fixed permissions live old x) :
      called body i input sig pk c cur flags x = start body i input sig pk x := called_same h.2
  have spans' := spans.kept same
  have moved : Spend.TxRead.SameHeader (called body i input sig pk c cur flags) 0x2000
      (c.vm + 8) := fun k => by
    have lt := k.isLt
    have place : ((0x2000 : Word) + BitVec.ofNat 64 (8 * k.val)).toNat = 0x2000 + 8 * k.val := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (0x2000 + _ % _) % _ = _
      omega
    refine Eq.trans ?_ ((header_same (base := start body i input sig pk) (flags := flags)
      (index := i) (size := pk.length) laid (.inl (by decide)) k).trans
        (called_read (interval (by omega) fun x lo hi => ⟨by omega, fun mine => ?_⟩)).symm)
    · refine called_read ?_
      have at_ := Multisig.Scene.spot_nat (o := 8 + 8 * k.val) (by omega)
      rw [laid.vm, show (8 : Word) = BitVec.ofNat 64 8 from rfl, Multisig.Scene.spot_add,
        Multisig.Scene.spot_add, Nat.zero_add]
      refine interval (by omega) fun x lo hi => ⟨by omega, fun mine => ?_⟩
      have := records mine
      omega
    have := records mine
    omega
  refine ⟨moved.spans ?_ ?_, moved.sized (sized.kept same spans), ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := spans'
    have up {b : Word} {n : Nat} (s : Span (Fixed permissions live old) b n) :
        Span (Seen permissions given) b n := s.mono fun _ h => ⟨h.1, given_lasting h.2⟩
    exact ⟨up h1, up h2, up h3, fun j lt => up (h4 j lt), fun j lt => up (h5 j lt),
      fun j lt => up (h6 j lt), fun j lt => up (h7 j lt)⟩
  · rw [laid.vm]
    exact given_high (by decide) (by decide) (by decide) (by decide)
  exact moved.body.trans ((spans.body same).trans (Spend.TxRead.readBody seen))

/-- The engine of the example meets the assumptions of the opcode. -/
theorem desk_env (l : Fits body i input sig pk) (laid : Laid c cur) (text : cur.text = 0x9000)
    (cap : pk.length ≤ cur.cap ∧ cur.cap < 2 ^ 63) (cut : cur.sep ≤ pk.length)
    (own : c.thread = thread) (kind : c.witness = false) (rows : c.rows = 1003)
    (counts : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length)
    (ops : c.ops + c.keys.length ≤ 201) :
    Env permissions given c cur i flags pk (called body i input sig pk c cur flags) := by
  have word_at {k : Nat} (few : k < 61) := engine_at (body := body) (i := i) (input := input)
    (sig := sig) (pk := pk) (flags := flags) laid few
  have vm := laid.vm
  have size := c.items_length
  have height := laid.height
  have small := l.pkSmall
  obtain ⟨table, count, index⟩ := laid.table
  have record : cur.record = c.vm + BitVec.ofNat 64 440 := by
    rw [Cursor.record, table, index, vm, Multisig.Scene.spot_add, word]
    decide
  have slot_nat {d : Nat} (few : d ≤ 1000) :
      (StackPush.slot c.main d).toNat = 0x11000000 + (488 + 24 * d) := by
    rw [StackPush.slot, laid.main, word, Multisig.Scene.spot_add,
      Multisig.Scene.spot_nat (by omega)]
  have base : c.vm.toNat = 0x11000000 := by rw [vm]; decide
  exact {
    engine := by
      rw [vm]
      exact interval (by decide) fun x lo hi =>
        ⟨Nat.le_trans (by decide) lo,
          hi.trans (show (Multisig.Scene.spot 0).toNat + 440 < 2 ^ 47 by decide)⟩
    fixed := by
      rw [vm]
      refine ⟨?_, ?_, ?_⟩ <;>
        exact (given_high (by decide) (by decide) (by decide) (by decide)).mono fun _ h => h.2
    flags := by
      have low := engine_low (body := body) (i := i) (input := input) (sig := sig) (pk := pk)
        (flags := flags) laid (k := 0) (n := 4) (by decide) (by decide)
      rw [show c.vm + BitVec.ofNat 64 (8 * 0) = c.vm from BitVec.add_zero _] at low
      refine low.trans ?_
      change Spend.flagWord flags &&& _ = _
      unfold Spend.flagWord
      generalize Spend.btcdFlagWord flags = bits
      simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub]
      bv_decide
    lax := (engine_low laid (k := 39) (n := 1) (by decide) (by decide)).trans (by
      change 0 &&& _ = _
      exact BitVec.zero_and)
    mode := by
      unfold ISA.Multisig.Mode
      rw [kind]
      exact word_at (k := 49) (by decide)
    tap := word_at (k := 53) (by decide)
    cache := word_at (k := 11) (by decide)
    index := word_at (k := 9) (by decide)
    header := ⟨word_at (k := 36) (by decide), rows ▸ word_at (k := 38) (by decide)⟩
    scripts := ⟨word_at (k := 16) (by decide), word_at (k := 17) (by decide)⟩
    place := ⟨word_at (k := 19) (by decide), word_at (k := 21) (by decide)⟩
    record := by
      rw [record]
      refine ⟨?_, word_at (k := 55) (by decide), ?_, ?_⟩
      · rw [vm]
        exact given_high (by decide) (by decide) (by decide) (by decide)
      · rw [BitVec.add_assoc]
        exact word_at (k := 56) (by decide)
      rw [BitVec.add_assoc]
      exact word_at (k := 57) (by decide)
    code := by
      have low : Low 0x9000 pk.length := .inl ⟨by decide, by
        change 0x9000 + pk.length ≤ _
        omega⟩
      rw [text]
      refine ⟨(fixed low).mono fun _ h => ⟨h.1, given_lasting h.2⟩, fun j lt => ?_⟩
      rw [called_same ((fixed low).2 j lt).2]
      refine (start_low ?_).trans (Spend.SplitFixture.lockingWith l.front j lt)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (0x9000 + j % _) % _ < _
      omega
    tx := (transaction l laid).1
    sized := (transaction l laid).2.1
    rows := fun j x at_ => by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have pos := slot_nat (d := c.below + j) (by omega)
      have span := given_high (a := StackPush.slot c.main (c.below + j)) (n := 24) (by omega)
        (by omega) (by omega) (by omega)
      have row := row_at (tx := 0x2000) (base := start body i input sig pk) (flags := flags)
        (index := i) (size := pk.length) laid at_
      have quiet : Span (fun x => x.toNat < 0x11110000 ∧ ¬arena.Record x)
          (StackPush.slot c.main (c.below + j)) 24 :=
        interval (by omega) fun x lo hi => ⟨by omega, fun mine => by
          have := records mine
          omega⟩
      exact ⟨span, (called_read (quiet.field 0 8 (by decide))).trans row.1,
        (called_read (quiet.field 8 8 (by decide))).trans row.2.1,
        (called_read (quiet.field 16 8 (by decide))).trans row.2.2⟩
    items := fun x mem => by
      obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨ptr, wide, short⟩ := laid.items j x at_
      have pos : x.ptr.toNat = 0x11000000 + (0x8000 + 1024 * j) := by
        rw [ptr, Multisig.Scene.spot_nat (by omega)]
      have span := given_high (a := x.ptr) (n := x.bytes.length) (by omega) (by omega) (by omega)
        (by omega)
      refine ⟨span, fun b hb => ?_, short, by omega, by omega⟩
      have one := span.2 b hb
      exact (called_low (by have := one.2.1; omega) one.2.2.1).trans (item_at laid at_ hb)
    target := by
      have pos := slot_nat (d := c.below) (by omega)
      exact interval (by omega) fun x lo hi =>
        ⟨show 0x4000000 ≤ x.toNat by omega, by omega⟩
    outside := fun t mem => by
      have pos := slot_nat (d := c.below) (by omega)
      have below {b : Word} {n : Nat} (low : b.toNat + n ≤ 0x110001e8) :
          DisjointRead (StackPush.slot c.main c.below) 24 b n :=
        apart (by omega) (by omega) (.inr (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact below (by dsimp only; omega)
      · exact below (by decide +kernel)
      · exact below (by decide)
      rw [own]
      exact apart (by omega) (by decide) (.inl (by
        rw [guard_at]
        omega))
    fits := ⟨by omega, by rw [record, vm]; decide, cap, cut⟩
    small := by omega
    counts := counts
    ops := ops
    height := by rw [rows]; omega }

/-- The linked program of the example. -/
theorem desk_image (l : Fits body i input sig pk) :
    Multisig.Image permissions given (called body i input sig pk c cur flags) := by
  have frame := desk_frame (depth := 4096) (first := start body i input sig pk)
    (called_used (body := body) (i := i) (input := input) (sig := sig) (pk := pk) (c := c)
      (cur := cur) (flags := flags)) (by decide) (fun x h => given_lasting h)
    (fun x h => called_same h) guard_held start_guard
  have base := (image l).now frame fun x h => given_lasting h
  exact { base with
    opcode := fun t mem => by
      have mem' : t ∈ multisig := mem
      exact (linked l (t := t) (by
        simp only [code, List.mem_append, mem', or_true, true_or])).later frame
          fun x h => given_lasting h
    descriptors := fun t mem => by
      have mem' : t ∈ constants := by
        simp only [Multisig.tables, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> simp [constants]
      exact (constant l (t := t) (by
        simp only [data, List.mem_append, mem', or_true, true_or])).later frame
          fun x h => given_lasting h }

private theorem charge_le (n : Nat) : arena.heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

private theorem removal_small (small : script.length ≤ 10000)
    (short : ∀ s ∈ sigs, s.length ≤ 520) :
    Multisig.removalCost arena.heap script sigs ≤ sigs.length * 20000 := by
  induction sigs generalizing script with
  | nil => exact Nat.zero_le _
  | cons sig rest ih =>
    have less := BaseVerify.deleted_length script sig
    have rest' := ih (less.trans small) fun s mem => short s (.tail _ mem)
    have top := short sig (.head _)
    have push := Script.pushEncoding_length_le top
    have c1 := charge_le (Script.pushEncoding sig).length
    have c2 := charge_le script.length
    rw [Multisig.removalCost, Removal.charge, List.length_cons]
    omega

private theorem final_length (script : List UInt8) (sigs : List (List UInt8)) :
    (sigs.foldl (fun code sig => Script.findAndDelete code (Script.pushEncoding sig))
      script).length ≤ script.length := by
  induction sigs generalizing script with
  | nil => exact le_rfl
  | cons sig rest ih => exact (ih _).trans (BaseVerify.deleted_length script sig)

/-- One call of the opcode takes less than 1 GiB, under the legacy rules and under
the witness rules. -/
theorem multisig_small {wire : Nat} (same : Spend.TxRead.body m (c.vm + 8) = body)
    (limits : Spend.TxLimits body) (cheap : wire ≤ 1024) (small : script.length ≤ 10000)
    (short : ∀ x ∈ c.sigs, x.bytes.length ≤ 520)
    (counts : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length) :
    Multisig.multisigCost arena.heap 0 (DoubleHash.cost arena.heap 32) 0 wire c script m ≤
      2 ^ 30 := by
  have ins := congrArg (fun b : TxBody => b.inputs.val.length) same
  have outs := congrArg (fun b : TxBody => b.outputs.val.length) same
  simp only [Spend.TxRead.body_inputs, Spend.TxRead.body_outputs] at ins outs
  have few := limits.inputs
  have some' := limits.outputs
  have removal := removal_small (sigs := c.sigs.reverse.map Item.bytes) small fun s mem => by
    obtain ⟨x, at_, rfl⟩ := List.mem_map.mp mem
    exact short x (List.mem_reverse.mp at_)
  rw [List.length_map, List.length_reverse] at removal
  have final : (Multisig.finalCode c script).length ≤ script.length := by
    rw [Multisig.finalCode, Script.multisigScriptCode]
    split
    · exact final_length _ _
    · exact le_rfl
  have pass : Multisig.passCost arena.heap 0 (DoubleHash.cost arena.heap 32) 0 wire c
      (Multisig.finalCode c script).length m ≤ 2 ^ 25 := by
    have c1 := charge_le 24
    cases kind : c.witness
    swap
    · simp only [Multisig.passCost, Multisig.digestCost, kind, ite_true, SegwitHash.cost,
        SegwitHash.hashing, Segwit.total]
      have c7 := charge_le 32
      have c8 := charge_le 120
      have c9 := charge_le 8
      have c10 := charge_le 4
      have c11 := charge_le 1
      omega
    simp only [Multisig.passCost, Multisig.digestCost, kind, Bool.false_eq_true, ite_false,
      Legacy.charge, Clone.charge, DoubleHash.cost, ins, outs]
    have c2 := charge_le (Multisig.finalCode c script).length
    have c3 := charge_le (8 * body.inputs.val.length)
    have c4 := charge_le (8 * body.outputs.val.length)
    have c5 := charge_le (96 * body.inputs.val.length)
    have c6 := charge_le (32 * body.outputs.val.length)
    have c7 := charge_le 32
    have c8 := charge_le 120
    have c9 := charge_le 8
    have c10 := charge_le 4
    omega
  have passes := Nat.mul_le_mul counts.1 pass
  have records := Nat.mul_le_mul (counts.2.trans counts.1) (charge_le 32)
  have c1 := charge_le (24 * c.keys.length)
  have c2 := charge_le (8 * c.sigs.length)
  have c3 := charge_le 24
  have c4 := charge_le 1
  unfold Multisig.multisigCost
  omega

/-- The registers at the call. -/
def frameRegisters : Nat → Word := fun
  | 4 => desk
  | 6 => Multisig.Scene.spot 0
  | 14 => thread
  | _ => 0

/-- The state at the call. -/
def calling (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8) (c : Call)
    (cur : Cursor) (flags : Script.Flags) (f : Flags) (fs : Word) : State :=
  ⟨Multisig.here, frameRegisters, f, called body i input sig pk c cur flags, fs⟩

/-- The two words of the engine that the opcode writes are no inputs. -/
private theorem gaps_free : ∀ q ∈ Multisig.gaps (Multisig.Scene.spot 0),
    0x4000000 ≤ q.1.toNat ∧ q.1.toNat + q.2 ≤ 0x11110000 ∧
      ∀ x, given x → q.2 ≤ (x - q.1).toNat := by
  intro q mem
  simp only [Multisig.gaps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> refine ⟨by decide, by decide, fun x h => ?_⟩
  · have := h.2.2.1
    rw [BitVec.toNat_sub, show (Multisig.Scene.spot 0 + 296).toNat = 0x11000128 by decide]
    omega
  have := h.2.2.2
  rw [BitVec.toNat_sub, show (Multisig.Scene.spot 0 + 376).toNat = 0x11000178 by decide]
  omega

/-- The example meets all assumptions about opcodeCheckMultiSig. So the opcode
returns the answer of the Script rule, without any assumption about the machine.
The operands, the script and the transaction are any that fit in the example. -/
theorem multisig_example {below ops cap sep : Nat} {dummy need total : List UInt8}
    {sigs keys : List (List UInt8)} {back outer fs : Word} {f : Flags}
    (bounds : Spend.TxLimits ctx.tx.body)
    (selected : ctx.tx.body.inputs.val[ctx.index]? = some input)
    (unlocking : input.scriptSig.code.val.length ≤ 10000) (locking : script.length ≤ 10000)
    (wide : script.length ≤ cap ∧ cap < 2 ^ 63) (cut : sep ≤ script.length)
    (parses : Spend.Parses (script.drop sep))
    (counts : keys.length ≤ 20 ∧ sigs.length ≤ keys.length) (budget : ops + keys.length ≤ 201)
    (height : below + (sigs.length + keys.length + 3) ≤ 1000)
    (short : ∀ x ∈ dummy :: (sigs ++ need :: (keys ++ [total])), x.length ≤ 520)
    (count : decode total = keys.length ∧ total.length ≤ 4)
    (needed : decode need = sigs.length ∧ need.length ≤ 4) (canonical : back.toNat < 2 ^ 47) :
    let c := Multisig.Scene.call thread back outer below ops dummy need total sigs keys
    let s := calling ctx.tx.body ctx.index input input.scriptSig.code.val script c
      (Multisig.Scene.cursor 0x9000 cap sep) flags f fs
    Served permissions (Services.library arena) (fun t => Back s t ∧
      Multisig.Returned permissions arena.heap c
        (Spend.multisigAnswer flags ctx .base (script.drop sep) dummy sigs keys) s t ∧
      GoEffect permissions writerAssert arena.heap desk (Multisig.written c ++ [(desk + 8, 40)])
        (Multisig.multisigCost arena.heap 0 (DoubleHash.cost arena.heap 32) 0 0 c (script.drop sep)
          s.mem) s.mem t.mem) s := by
  intro c s
  have l : Fits ctx.tx.body ctx.index input input.scriptSig.code.val script :=
    fits_of bounds selected rfl unlocking locking
  have laid : Laid c (Multisig.Scene.cursor 0x9000 cap sep) :=
    Multisig.Scene.call_laid height short
  have signatures : c.sigs.map Item.bytes = sigs := Multisig.Scene.call_sigs
  have publics : c.keys.map Item.bytes = keys := Multisig.Scene.call_keys
  have many : c.sigs.length = sigs.length := by rw [← signatures, List.length_map]
  have few : c.keys.length = keys.length := by rw [← publics, List.length_map]
  have env := desk_env (flags := flags) l laid rfl wide cut rfl rfl rfl
    (by rw [few, many]; exact counts)
    (by rw [few]; exact budget)
  have tx := transaction (flags := flags) l laid
  have used : arena.used s.mem = taken := called_used
  have cost : Multisig.multisigCost arena.heap 0 (DoubleHash.cost arena.heap 32) 0 0 c
      (script.drop sep) s.mem ≤ 2 ^ 30 :=
    multisig_small tx.2.2 bounds (Nat.zero_le _) ((List.length_drop ▸ Nat.sub_le _ _).trans locking)
      (fun x mem => short _ (.tail _ (List.mem_append_left _
        (signatures ▸ List.mem_map_of_mem mem))))
      (by rw [few, many]; exact counts)
  have image := desk_image (c := c) (cur := Multisig.Scene.cursor 0x9000 cap sep) (flags := flags) l
  have back_at : readLE s.mem desk 8 = back := called_back
  have guard : readLE s.mem (thread + 16) 8 = stackLimit :=
    (Spend.TxRead.Spans.keep (fun _ h => called_same h) guard_held).trans start_guard
  have frame : GoFrame permissions arena.heap ⟨desk, 4096, 48⟩ thread given s.mem s.mem :=
    desk_frame used (by decide) (fun _ h => h) (fun _ _ => rfl)
      (guard_held.mono fun _ h => given_lasting h) guard
  have out := Multisig.checkMultiSig_run (s := s) (c := c) (index := ctx.index) (ctx := ctx)
    (depth := 4096) (d := 0) (askFee := 0)
    (enter := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (image.opcode _ (List.mem_cons_self ..)).2.2, by
      rw [show s.regs 4 = desk from rfl, back_at]
      exact canonical, frame⟩)
    (calls := Services.calls usable le_rfl) (image := image) (deep := by decide) (at_ := rfl)
    (thread := rfl) (back := back_at) (env := env) (lent := fun q mem =>
      have ⟨down, up, free⟩ := gaps_free q mem
      desk_owned used (by decide) down up free)
    (items := engine_at (k := 37) laid (by decide)) (count := engine_at (k := 47) laid (by decide))
    (total := by rw [few]; exact count) (need := by rw [many]; exact needed)
    (signs := ⟨tx.2.2.symm, rfl, by
      have := (List.getElem?_eq_some_iff.mp selected).1
      have ins := congrArg (fun b : TxBody => b.inputs.val.length) tx.2.2
      simp only [Spend.TxRead.body_inputs] at ins
      exact this.trans_eq ins.symm⟩)
    (segwit := fun no => nomatch no) (parses := parses) (cached := called_cached)
    (room := cost.trans (by
      change _ ≤ 8 * (0xf1fff800000 - arena.used s.mem)
      rw [used]
      decide))
  rw [signatures, publics] at out
  exact out

end BtcLean.Impl.ISA.X86.Model
