import BtcLean.Impl.ISA.RV64.ModelDesk
import BtcLean.Impl.ISA.RV64.MultisigRun
import BtcLean.Impl.ISA.RV64.ScriptHashSignInputs

/-!
  # The assumptions about btcd's RV64 opcodeCheckMultiSig can be met

  The theorem about the opcode assumes facts about the caller, the engine, the
  linked program, the Go runtime and the library functions. If two of them
  contradicted each other, the theorem would say nothing. This module gives a
  state, a runtime and a library that meet all of them at once.

  Checked claims:
  * The example meets all assumptions for every script, every position after a
    separator and all operands within the limits of Script.
  * So the opcode returns the answer of the Script rule on the example, without
    any further assumption about the machine.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Script (SpendContext)
open BtcLean.Script.ScriptNum (decode)
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item Seen Signs)
open BtcLean.Impl.ISA.Multisig.Scene (Laid engine_word engine_part spot_nat spot_add row_at
  item_at header_same)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Multisig (Env Frame Paused)
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {unlocking script : List UInt8} {c : Call} {cur : Cursor} {flags : Script.Flags}
  {a b x : Word} {n k : Nat} {ctx : SpendContext} {sigs : List (List UInt8)}

private theorem apart (one : a.toNat + n ≤ 2 ^ 64) (two : b.toNat + k ≤ 2 ^ 64)
    (gap : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) : DisjointRead a n b k := by
  intro i hi
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The two words of the engine that the opcode writes are neither inputs nor
records. -/
private theorem gaps_free (h : Given x ∨ arena.strict.records x) :
    Outside (Multisig.gaps (BtcLean.Impl.ISA.Multisig.Scene.spot 0)) x := by
  have away : ¬(0x11000128 ≤ x.toNat ∧ x.toNat < 0x11000130) ∧
      ¬(0x11000178 ≤ x.toNat ∧ x.toNat < 0x11000180) := by
    rcases h with (input | high) | mine
    · unfold Input at input
      omega
    · exact high.2
    have := record_cells mine
    omega
  intro q mem
  simp only [Multisig.gaps, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · change 8 ≤ (x - 0x11000128).toNat
    rw [BitVec.toNat_sub, show (0x11000128 : Word).toNat = 0x11000128 from rfl]
    omega
  change 8 ≤ (x - 0x11000178).toNat
  rw [BitVec.toNat_sub, show (0x11000178 : Word).toNat = 0x11000178 from rfl]
  omega

private theorem text_sub : ∀ t ∈ Multisig.texts, t ∈ Digest.codeParts ++ code := by
  simp only [Multisig.texts, BaseVerify.texts, Removal.texts, Push.texts, Deletion.texts,
    Legacy.texts, Separators.texts, Clone.texts, SigParse.texts, List.cons_append,
    List.nil_append]
  pick_images

private theorem type_sub : ∀ t ∈ Multisig.datas, t ∈ Digest.constantParts ++ data := by
  simp only [Multisig.datas, SigParse.data, Legacy.types, Clone.types, List.cons_append,
    List.nil_append]
  pick_images

section

variable (one : unlocking.length ≤ 10000) (two : script.length ≤ 10000)

include one two

/-- The transaction in the engine is the one of the example. -/
private theorem transaction (laid : Laid c cur) :
    let m := called unlocking script c cur flags
    Spend.TxRead.Spans (Seen access Given) m (c.vm + 8) ∧ Spend.TxRead.Aligned m (c.vm + 8) ∧
      Spend.TxRead.Sized m (c.vm + 8) ∧
      Spend.TxRead.body m (c.vm + 8) = Spend.TxRead.body (mem unlocking script .none) tx := by
  have source := spans (wit := .none) one two
  have same (x : Word) (h : OpCheckSig.Far access Input old x) :
      called unlocking script c cur flags x = mem unlocking script .none x := called_same h.live
  have moved : Spend.TxRead.SameHeader (called unlocking script c cur flags) tx (c.vm + 8) :=
    header_same laid (.inr (by decide))
  refine ⟨moved.spans ?_ ?_, moved.aligned (ScriptHash.aligned_kept (aligned one two) same source)
    (by rw [laid.vm]; decide), moved.sized ((sized one two).kept same source),
    moved.body.trans (source.body same)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := source.kept same
    have up {b : Word} {n : Nat} (s : Span (OpCheckSig.Far access Input old) b n) :
        Span (Seen access Given) b n := s.mono fun _ h => ⟨trivial, .inl h.live⟩
    exact ⟨up h1, up h2, up h3, fun j lt => up (h4 j lt), fun j lt => up (h5 j lt),
      fun j lt => up (h6 j lt), fun j lt => up (h7 j lt)⟩
  rw [laid.vm]
  exact given_high (by decide) (by decide) (by decide) (by decide)

/-- The engine of the example meets the assumptions of the opcode. -/
theorem desk_env (laid : Laid c cur) (three : c.rows = 1003) (text : cur.text = 0x40020000)
    (kind : c.witness = false) :
    Env access (hashes unlocking script .none) silent Given c cur 0 flags script
      (called unlocking script c cur flags) := by
  have word_at {k : Nat} (few : k < 61) := engine_word
    (base := mem unlocking script .none) (tx := tx)
    (flags := flags) (index := 0) (size := script.length) laid few
  have part_at {k n : Nat} (few : k < 61) (le : n ≤ 8) := engine_part
    (base := mem unlocking script .none)
    (tx := tx) (flags := flags) (index := 0) (size := script.length) laid few le
  have vm := laid.vm
  have height := laid.height
  obtain ⟨table, count, index⟩ := laid.table
  have record : cur.record = c.vm + BitVec.ofNat 64 440 := by
    rw [Cursor.record, table, index, vm, spot_add, word]
    decide
  have slot_nat {d : Nat} (few : d ≤ 1000) :
      (StackPush.slot c.main d).toNat = 0x11000000 + (488 + 24 * d) := by
    rw [StackPush.slot, laid.main, word, spot_add, spot_nat (by omega)]
  have base : c.vm.toNat = 0x11000000 := by rw [vm]; decide
  have own := transaction one two (flags := flags) laid
  have linked := images (wit := .none) one two
  have kept {a : Word} {n : Nat} (span : Span Input a n) :
      readLE (called unlocking script c cur flags) a n = readLE (mem unlocking script .none) a n :=
    Spend.TxRead.Spans.keep (fun _ h => called_same h) span
  have slot : Span Input btcdRV64Slot 8 := Low.input (by decide)
  have records : Span Input btcdRV64OpcodesBase (256 * 32) := Low.input (by decide)
  have hits : Span Input btcdRV64SuccessBase 256 := Low.input (by decide)
  have barrier : Span Input btcdRV64Barrier 4 := Low.input (by decide)
  have code := (script_spans one two).2
  exact {
    engine := ⟨readable (by omega), writable (by omega) (by omega), by omega⟩
    fixed := by
      rw [vm]
      refine ⟨?_, ?_, ?_⟩ <;>
        exact (given_high (by decide) (by decide) (by decide) (by decide)).mono fun _ h => h.2
    gap := fun x h => vm ▸ gaps_free (.inl h)
    flags := by
      have low := part_at (k := 0) (n := 4) (by decide) (by decide)
      rw [show c.vm + BitVec.ofNat 64 (8 * 0) = c.vm from BitVec.add_zero _] at low
      refine low.trans ?_
      change Spend.flagWord flags &&& _ = _
      unfold Spend.flagWord
      generalize Spend.btcdFlagWord flags = bits
      simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub]
      bv_decide
    lax := (part_at (k := 39) (n := 1) (by decide) (by decide)).trans (by
      change 0 &&& _ = _
      exact BitVec.zero_and)
    even := by rw [laid.main, spot_nat (by omega)]
    tap := word_at (k := 53) (by decide)
    mode := by
      unfold ISA.Multisig.Mode
      rw [kind]
      exact word_at (k := 49) (by decide)
    cache := .none silent.bare <| word_at (k := 11) (by decide)
    index := word_at (k := 9) (by decide)
    header := ⟨word_at (k := 36) (by decide), by
      rw [three]
      exact word_at (k := 38) (by decide)⟩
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
      rw [text]
      exact ⟨given_input code, fun j lt => (called_same (code.2 j lt)).trans
        (locking_byte one two lt)⟩
    tx := own.1
    lined := own.2.1
    sized := own.2.2.1
    slot := given_input slot
    records := given_input records
    hits := given_input hits
    tables := Separators.tables_kept (fun _ h => called_same h) slot records hits
      (tables_live one two)
    scalar := ⟨⟨trivial, .inl linked.scalar.1.live⟩,
      (called_same linked.scalar.1.live).trans linked.scalar.2⟩
    barrier := ⟨given_input barrier, (kept barrier).trans (barrier_off one two)⟩
    clear := by
      have pos := slot_nat (d := c.below) (by omega)
      have low : btcdRV64Barrier.toNat + 4 ≤ 0x10000000 := by decide
      exact ⟨apart (by omega) (by omega) (.inr (by omega)),
        apart (by omega) (by omega) (.inr (by omega))⟩
    outside := by
      have pos := slot_nat (d := c.below) (by omega)
      have low : btcdRV64OpCheckMultiSigBase.toNat + btcdRV64OpCheckMultiSig.size ≤ 0x10000000 := by
        decide +kernel
      exact apart (by omega) (by omega) (.inr (by omega))
    data := fun t mem =>
      have h := data_loaded (wit := .none) one two (type_sub t mem)
      ⟨h.2.1, h.2.2.1.mono fun _ => .inl, fun j lt =>
        (called_same (h.2.2.1.2 j lt)).trans (h.1 j lt)⟩
    text := fun t mem =>
      have h := code_linked (wit := .none) one two (text_sub t mem)
      ⟨h.1, h.2.1.mono fun _ => .inl, fun j lt =>
        (called_same (h.2.1.2 j lt)).trans (h.2.2 j lt)⟩
    images := ⟨fun x here =>
      have h := linked.services _ (List.mem_cons_self ..) x here
      ⟨⟨trivial, .inl h.1.live⟩, (called_same h.1.live).trans h.2⟩, fun _ none => none.elim⟩
    rows := fun j x at_ => by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have pos := slot_nat (d := c.below + j) (by omega)
      exact ⟨given_high (by omega) (by omega) (by omega) (by omega), row_at laid at_⟩
    items := fun x mem => by
      obtain ⟨j, at_⟩ := List.getElem?_of_mem mem
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      obtain ⟨ptr, wide, short⟩ := laid.items j x at_
      have pos : x.ptr.toNat = 0x11000000 + (0x8000 + 1024 * j) := by
        rw [ptr, spot_nat (by omega)]
      exact ⟨given_high (by omega) (by omega) (by omega) (by omega), fun b hb =>
        item_at laid at_ hb, short, by omega, by omega⟩
    target := by
      have pos := slot_nat (d := c.below) (by omega)
      exact writable (by omega) (by omega) }

end

private theorem charge_eq (n : Nat) : arena.strict.charge n = 8 * ((n + 7) / 8) := rfl

private theorem removal_small (small : script.length ≤ 10000)
    (short : ∀ s ∈ sigs, s.length ≤ 520) :
    Multisig.removalCost arena.strict script sigs ≤ sigs.length * 20000 := by
  induction sigs generalizing script with
  | nil => exact Nat.zero_le _
  | cons sig rest ih =>
    have less := Script.findAndDelete_length_le script (Script.pushEncoding sig)
    have rest' := ih (less.trans small) fun s mem => short s (.tail _ mem)
    have top := short sig (.head _)
    have push := Script.pushEncoding_length_le top
    rw [Multisig.removalCost, Removal.callCost, List.length_cons, charge_eq, charge_eq]
    omega

private theorem final_length (script : List UInt8) (sigs : List (List UInt8)) :
    (sigs.foldl (fun code sig => Script.findAndDelete code (Script.pushEncoding sig))
      script).length ≤ script.length := by
  induction sigs generalizing script with
  | nil => exact le_rfl
  | cons sig rest ih => exact (ih _).trans (Script.findAndDelete_length_le script _)

/-- One call of the opcode takes less than 1 MiB. -/
theorem multisig_small {code : List UInt8} {m : Memory} (one : unlocking.length ≤ 10000)
    (two : script.length ≤ 10000)
    (same : Spend.TxRead.body m (c.vm + 8) = Spend.TxRead.body (mem unlocking script .none) tx)
    (kind : c.witness = false) (small : code.length ≤ 10000)
    (short : ∀ x ∈ c.sigs, x.bytes.length ≤ 520)
    (counts : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length) :
    Multisig.multisigCost arena.strict (hashes unlocking script .none) silent 0 c code m ≤
      2 ^ 20 := by
  have ins : Spend.TxRead.count m (c.vm + 8 + 8) = 1 := by
    have := congrArg (fun b => b.inputs.val.length) same
    have eq := count_ins (wit := .none) one two
    simp only [Spend.TxRead.body, Spend.TxRead.table_length] at this
    exact this.trans eq
  have outs : Spend.TxRead.count m (c.vm + 8 + 32) = 1 := by
    have := congrArg (fun b => b.outputs.val.length) same
    have eq := count_outs (wit := .none) one two
    simp only [Spend.TxRead.body, Spend.TxRead.table_length] at this
    exact this.trans eq
  have removal := removal_small (sigs := c.sigs.reverse.map Item.bytes) small fun s mem => by
    obtain ⟨x, at_, rfl⟩ := List.mem_map.mp mem
    exact short x (List.mem_reverse.mp at_)
  rw [List.length_map, List.length_reverse] at removal
  have final : (Multisig.finalCode c code).length ≤ code.length := by
    have base : c.version = .base := by
      rw [Call.version, kind]
      rfl
    rw [Multisig.finalCode, base, Script.multisigScriptCode, ite_eq_left rfl]
    exact final_length _ _
  have pass : Multisig.passCost arena.strict (hashes unlocking script .none) silent 0 c
      (Multisig.finalCode c code).length m ≤ 12000 := by
    simp only [Multisig.passCost, Multisig.digestCost, kind, Bool.false_eq_true, ite_false,
      Legacy.callCost, Clone.cost, ins, outs, charge_eq, hashes, Digest.linked, silent]
    omega
  have passes := Nat.mul_le_mul counts.1 pass
  unfold Multisig.multisigCost
  simp only [charge_eq]
  omega

/-- The registers at the call. The return address is `back`. -/
def callRegs (back : Word) (j : Nat) : Word :=
  if j = 1 then back else if j = 2 then desk + 600
  else if j = 14 then BtcLean.Impl.ISA.Multisig.Scene.spot 0 else if j = 27 then thread else 0

/-- The example meets all assumptions about opcodeCheckMultiSig. So the opcode
returns the answer of the Script rule, without any assumption about the machine.
The operands and the script are any that fit in the example. -/
theorem multisig_example {below ops cap sep : Nat} {dummy need total : List UInt8}
    {sigs keys : List (List UInt8)} {back : Word}
    (body : ctx.tx.body = Spend.TxRead.body (mem unlocking script .none) tx) (first : ctx.index = 0)
    (one : unlocking.length ≤ 10000) (two : script.length ≤ 10000)
    (wide : script.length ≤ cap ∧ cap < 2 ^ 63) (cut : sep ≤ script.length)
    (parses : Spend.Parses (script.drop sep))
    (counts : keys.length ≤ 20 ∧ sigs.length ≤ keys.length) (budget : ops + keys.length ≤ 201)
    (height : below + (sigs.length + keys.length + 3) ≤ 1000)
    (short : ∀ x ∈ dummy :: (sigs ++ need :: (keys ++ [total])), x.length ≤ 520)
    (count : decode total = keys.length ∧ total.length ≤ 4)
    (needed : decode need = sigs.length ∧ need.length ≤ 4) (even : back &&& ~~~1 = back) :
    let outer := readLE (mem unlocking script .none) (desk + 600) 8
    let c := BtcLean.Impl.ISA.Multisig.Scene.call thread back outer below ops dummy need total
      sigs keys
    let start := called unlocking script c
      (BtcLean.Impl.ISA.Multisig.Scene.cursor 0x40020000 cap sep) flags
    Served access (library arena) (Multisig.Answered access arena.strict Given desk 0x10000 c start
      (Spend.multisigAnswer flags ctx .base (script.drop sep) dummy sigs keys)
      (Multisig.multisigCost arena.strict (hashes unlocking script .none) silent 0 c
        (script.drop sep)
        start)) ⟨btcdRV64OpCheckMultiSigBase, callRegs back, start⟩ := by
  intro outer c start
  have laid : Laid c (BtcLean.Impl.ISA.Multisig.Scene.cursor 0x40020000 cap sep) :=
    BtcLean.Impl.ISA.Multisig.Scene.call_laid height short
  have signatures : c.sigs.map Item.bytes = sigs := BtcLean.Impl.ISA.Multisig.Scene.call_sigs
  have publics : c.keys.map Item.bytes = keys := BtcLean.Impl.ISA.Multisig.Scene.call_keys
  have many : c.sigs.length = sigs.length := by rw [← signatures, List.length_map]
  have few : c.keys.length = keys.length := by rw [← publics, List.length_map]
  have own := transaction one two (flags := flags) laid
  have counts' : c.keys.length ≤ 20 ∧ c.sigs.length ≤ c.keys.length := by
    rw [few, many]
    exact counts
  have cost : Multisig.multisigCost arena.strict (hashes unlocking script .none) silent 0 c
      (script.drop sep) start ≤ 2 ^ 20 :=
    multisig_small one two own.2.2.2 rfl ((List.length_drop ▸ Nat.sub_le _ _).trans two)
      (fun x mem => short _ (.tail _ (List.mem_append_left _
        (signatures ▸ List.mem_map_of_mem mem)))) counts'
  have base : c.vm.toNat = 0x11000000 := rfl
  have paused : Paused access arena.strict Given desk 0x10000 c start (c.below + c.items.length)
      c.ops 0 [(600, c.outer)] start := {
    frame := desk_frame one two
    words := by
      intro q mem
      obtain rfl := List.mem_singleton.mp mem
      refine Spend.TxRead.Spans.keep (P := fun x => 0x11110000 ≤ x.toNat)
        (fun x high => BtcLean.Impl.ISA.Multisig.Scene.scene_low (.inr high))
        ⟨(by decide : (desk + word 600).toNat + 8 ≤ 2 ^ 64), ?_⟩
      intro i hi
      rw [Pinned.place (base := desk + word 600) (n := 8) (by decide) hi]
      exact Nat.le_add_right_of_le (by decide : 0x11110000 ≤ (desk + word 600).toNat)
    items := engine_word (k := 37) laid (by decide)
    count := engine_word (k := 47) laid (by decide)
    grown := .refl
    engine := ⟨by omega, fun i hi => by
      have at_ := Pinned.place (n := 440) (base := c.vm) (by omega) hi
      refine called_safe (fun mine => ?_) (.inr (.inl ⟨by omega, by omega⟩))
      have := record_cells mine
      omega⟩ }
  have frame : Frame arena.strict (hashes unlocking script .none) silent 0x1000
      ⟨desk, 0x10000, 648⟩ c
      (BtcLean.Impl.ISA.Multisig.Scene.cursor 0x40020000 cap sep) script := {
    even := even
    engine := ⟨by omega, fun i hi => by
      have at_ := Pinned.place (n := 440) (base := c.vm) (by omega) hi
      change 0x10000 + 648 ≤ (_ - (desk - word 0x10000)).toNat
      rw [BitVec.toNat_sub, at_, show (desk - word 0x10000).toNat = 0x200f0000 by decide]
      omega⟩
    free := fun x mine => gaps_free (.inr mine)
    deep := by change 424 + (0x1000 + 624) + 0 ≤ 0x10000 ∧ 0x1000 ≤ 0x10000; decide
    hash := by change 296 ≤ 0x1000 + 624; decide
    fits := ⟨by change 0 < 1 ∧ 1 < 2 ^ 63; decide,
      (by decide : (BtcLean.Impl.ISA.Multisig.Scene.spot 440 + word (24 * 0)).toNat % 8 = 0), wide,
      cut⟩
    small := by omega
    counts := counts'
    ops := by rw [few]; exact budget
    height := ⟨laid.height.trans (show 1000 ≤ 1003 by decide), show 1003 ≤ 1003 ∧ 1003 < 2 ^ 31
    by decide⟩ }
  have services := services (unlocking := unlocking) (locking := script) (wit := .none)
  rw [responds] at services
  have out := Multisig.checkMultiSig_run (ctx := ctx) (index := 0)
    (s := ⟨btcdRV64OpCheckMultiSigBase, callRegs back, start⟩) paused
    (desk_env one two (flags := flags) laid rfl rfl rfl) frame rfl rfl rfl rfl rfl
    (by rw [few]; exact count) (by rw [many]; exact needed)
    ⟨body.trans own.2.2.2.symm, first, by
      have eq := congrArg (fun b => b.inputs.val.length) own.2.2.2
      have one_ := count_ins (wit := .none) one two
      simp only [Spend.TxRead.body, Spend.TxRead.table_length] at eq
      exact (eq.trans one_).symm ▸ Nat.one_pos⟩ (fun no => nomatch no) parses
    (cost.trans ((by decide : 2 ^ 20 ≤ 0x800000).trans (called_room one two)))
    services.1.calls services.1.covers
  rw [signatures, publics] at out
  exact out

end BtcLean.Impl.ISA.RV64.Example
