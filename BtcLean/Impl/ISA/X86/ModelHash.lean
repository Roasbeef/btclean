import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.Spend.BodyMoved
import BtcLean.Impl.ISA.Spend.OneInput
import BtcLean.Impl.ISA.X86.GoServicesHash
import BtcLean.Impl.ISA.X86.LoopRedeemJob
import BtcLean.Impl.ISA.X86.ModelHashWorld
import BtcLean.Impl.ISA.X86.ModelKey
import BtcLean.Impl.ISA.X86.OpCheckSigImageNow
import BtcLean.Impl.ISA.X86.PayToHashAgree

/-!
  # The assumptions about btcd's P2SH spends on x86-64 can hold

  The theorems about P2SH assume facts about the caller, the engine, the code,
  the runtime and the cryptographic calls. If these facts contradicted each
  other, the theorems would say nothing. This module gives one call of Execute
  that meets them all, for every spend that fits in the example memory.

  Checked claims:
  * Every P2SH spend around P2PK and P2PKH that fits in the example meets all
    assumptions of the theorems.
  * On the example, btcd's Execute agrees with the Script rule, without any
    assumption about the machine.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Script (SpendContext Token scriptCheck payToPubKeyHashScript)
open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (flagWord payToScriptHashScript KeyScript PushSequence)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting Fixed)
open BtcLean.Impl.ISA.X86.PayToHash (View Opened Signer Verdict)

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk digest bytes inner : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {f : Flags} {prior : List Token}
  {redeem signature pub push : Token} {mark : Bool}

/-- The loop of the example. -/
def site : Site where
  old := old
  fs := 0
  g := thread
  vm := spot 0
  pair := spot 55
  main := spot 61
  bp := 0
  ra := 0x400000
  depth := 4096

/-- The fields of the engine of the example. -/
def opening (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (flags : Script.Flags) : View where
  flags := flagWord flags
  list := spot 55
  count := 2
  limit := 2
  index := 0
  ordinal := 0
  separator := 0
  saved := (0, 0, 0)
  items := 0
  counted := 0
  script := (0xc000, word sig.length, word sig.length)
  offset := 0
  seen := 0xffffffff
  tx := fun k => readLE (start body i input sig pk) (0x2000 + BitVec.ofNat 64 (8 * k)) 8
  input := word i

/-- The caller has just called Execute. -/
def arriving (mark : Bool) (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (flags : Script.Flags) (f : Flags) : State :=
  executing f (board mark body i input sig pk flags)

private theorem whole (v : Word) (n : Nat) (h : n = 0) :
    v >>> n &&& BitVec.ofNat 64 (2 ^ (8 * 8) - 1) = v := by
  subst h
  exact (BitVec.and_allOnes).trans (BitVec.ushiftRight_zero _)

/-- The engine has these fields. -/
private theorem board_holds : Holds (board true body i input sig pk flags) (spot 0)
    ((opening body i input sig pk flags).fields (spot 61)) := by
  have low : flagWord flags >>> 0 &&& BitVec.ofNat 64 (2 ^ (8 * 4) - 1) = flagWord flags := by
    cases flags
    decide +revert +kernel
  have part (v : Word) (o w : Nat) (r : Word)
    (h : v >>> (8 * (o % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * w) - 1) = r) := h
  have version := part 0x10000 80 2 0 (by decide)
  have marker := part 0x10000 82 1 1 (by decide)
  have offset := part 0 204 4 0 (by decide)
  have seen := part 0xffffffff 208 4 0xffffffff (by decide)
  have minimal := part 0 312 1 0 (by decide)
  unfold Holds
  simp only [View.fields, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine (board_part (o := _) (w := _) ?_ ?_).trans ?_ <;>
    first
    | decide
    | exact low
    | exact whole _ _ rfl
    | exact version
    | exact marker
    | exact offset
    | exact seen
    | exact minimal

/-- The table entry of EQUALVERIFY refers to its name. -/
private theorem named (l : Fits body i input sig pk) :
    readLE (start body i input sig pk) (Tokenizer.record btcdAMD64OpcodesBase 136 + 8) 8 =
        btcdAMD64EqualVerifyNameBase ∧
      readLE (start body i input sig pk) (Tokenizer.record btcdAMD64OpcodesBase 136 + 16) 8 =
        14 := by
  have byte := loaded l (seg := .table btcdAMD64OpcodesBase btcdAMD64Opcodes)
    (field_mem (by simp [fields]))
  have one : ∀ j < 8, (RV64.EngineWitness.Segment.table btcdAMD64OpcodesBase
      btcdAMD64Opcodes).byte (4360 + j) =
        (btcdAMD64EqualVerifyNameBase >>> (8 * j)).truncate 8 := by
    decide +kernel
  have two : ∀ j < 8, (RV64.EngineWitness.Segment.table btcdAMD64OpcodesBase
      btcdAMD64Opcodes).byte (4368 + j) = ((14 : Word) >>> (8 * j)).truncate 8 := by
    decide +kernel
  have size : btcdAMD64Opcodes.size = 256 := by decide +kernel
  have at_ (o j : Nat) : btcdAMD64OpcodesBase + word o + BitVec.ofNat 64 j =
      btcdAMD64OpcodesBase + word (o + j) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  constructor
  · refine (Multisig.Scene.read_part (a := btcdAMD64OpcodesBase + word 4360) le_rfl
      fun j lt => ?_).trans BitVec.and_allOnes
    rw [at_, ← one j lt]
    exact byte _ (by change _ < btcdAMD64Opcodes.size * 32; omega)
  refine (Multisig.Scene.read_part (a := btcdAMD64OpcodesBase + word 4368) le_rfl
    fun j lt => ?_).trans BitVec.and_allOnes
  rw [at_, ← two j lt]
  exact byte _ (by change _ < btcdAMD64Opcodes.size * 32; omega)

/-- The inputs of the example keep their values. -/
theorem lasting_frame (l : Fits body i input sig pk) :
    GoFrame permissions arena.heap (loopArea old 4096) thread (Lasting live old)
      (start body i input sig pk) (board mark body i input sig pk flags) :=
  board_frame board_used (by decide) (fun _ => issued_lasting) (fun _ => board_same) guard_held
    (word_loaded l (field_mem (by simp [fields])))

/-- The linked program outside the signature check, before NewEngine runs. The inputs are only
the bytes of the linked program. -/
theorem first_image_root (l : Fits body i input sig pk) :
    PayToHash.Image permissions Rooted (start body i input sig pk) where
  user := Model.user
  code := fun t mem => linked_root l (by
    simp only [PayToHash.texts, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [code, OpCheckSig.texts, HashDriver.texts, Wire.lendTexts, engine, hashing])
  data := fun t mem => constant_root l (by
    simp only [PayToHash.tables, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [data, OpCheckSig.tables, constants, GoElement.base, GoElement.image])
  opcodes := (image_root l).opcodes
  named := named l

/-- The same with all bytes that never change as inputs. -/
theorem first_image (l : Fits body i input sig pk) :
    PayToHash.Image permissions (Lasting live old) (start body i input sig pk) :=
  (first_image_root l).steady fun _ h => ⟨rooted_lasting h, rfl⟩

/-- The linked program outside the signature check. -/
theorem hash_image (l : Fits body i input sig pk) :
    PayToHash.Image permissions issued (board mark body i input sig pk flags) := by
  have frame := lasting_frame (mark := mark) (flags := flags) l
  have sub := fun x (h : Lasting live old x) => issued_lasting h
  have before := first_image l
  exact {
    user := Model.user
    code := fun t mem => (before.code t mem).later frame sub
    data := fun t mem => (before.data t mem).later frame sub
    opcodes := ((image l).now frame sub).opcodes
    named := by
      have quiet (o : Nat) (few : o + 8 ≤ 256 * 32) :
          Span (Lasting live old) (btcdAMD64OpcodesBase + word o) 8 :=
        ((before.opcodes.records).mono fun _ h => h.2).field o 8 few
      have now := named l
      exact ⟨(Spend.TxRead.Spans.keep (fun _ h => board_same h) (quiet 4360 (by decide))).trans
        now.1, (Spend.TxRead.Spans.keep (fun _ h => board_same h) (quiet 4368 (by decide))).trans
          now.2⟩ }

/-- The transaction of the example before NewEngine runs. -/
theorem posted (l : Fits body i input sig pk) :
    Spend.TxRead.Spans (Fixed permissions live old) (start body i input sig pk) 0x2000 ∧
      Spend.TxRead.Sized (start body i input sig pk) 0x2000 ∧
      Spend.TxRead.Aligned (start body i input sig pk) 0x2000 ∧
      Spend.TxRead.body (start body i input sig pk) 0x2000 = body := by
  have seen := l.complete
  refine ⟨seen.spans ?_ (fixed (.inl (by decide))) fun x mine => ?_,
    ⟨seen.full, by rw [Spend.TxRead.readBody seen]; exact l.bounds.short⟩,
    seen.aligned (by decide), Spend.TxRead.readBody seen⟩
  · have := (List.getElem?_eq_getElem seen.valid).symm.trans l.selected
    rw [Option.some.inj this, l.script]
    exact l.sigSmall
  unfold Spend.TxFixture.Held at mine
  have low : Low x 1 := by unfold Low; omega
  simpa using (fixed low).2 0 (by decide)

/-- The transaction in the engine is the one of the example. -/
theorem transaction (l : Fits body i input sig pk) :
    Spend.TxRead.Spans (PayToHash.Of permissions issued (spot 0))
        (board mark body i input sig pk flags) (spot 0 + 8) ∧
      Spend.TxRead.Sized (board mark body i input sig pk flags) (spot 0 + 8) ∧
      Spend.TxRead.Aligned (board mark body i input sig pk flags) (spot 0 + 8) ∧
      Spend.TxRead.body (board mark body i input sig pk flags) (spot 0 + 8) = body := by
  obtain ⟨spans, sized, aligned, text⟩ := posted l
  have same (x : Word) (h : Fixed permissions live old x) :
      board mark body i input sig pk flags x = start body i input sig pk x := board_same h.2
  have spans' := spans.kept same
  have moved : Spend.TxRead.SameHeader (board mark body i input sig pk flags) 0x2000
      (spot 0 + 8) := fun k => by
    have lt := k.isLt
    have one := spans.header.field (8 * k.val) 8 (by omega)
    refine Eq.trans ?_ (Spend.TxRead.Spans.keep same one).symm
    rw [show spot 0 + 8 + BitVec.ofNat 64 (8 * k.val) = spot 0 + word (8 * (k.val + 1)) by
      rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        Nat.mul_succ, Nat.add_comm 8], board_word (by omega), engineWord,
      ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
  refine ⟨moved.spans ?_ ?_, moved.sized (sized.kept same spans),
    moved.aligned (RV64.Legacy.aligned_after same spans aligned) (by decide), ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := spans'
    have up {b : Word} {n : Nat} (s : Span (Fixed permissions live old) b n) :
        Span (PayToHash.Of permissions issued (spot 0)) b n :=
      s.mono fun _ h => ⟨h.1, .inl (issued_lasting h.2)⟩
    exact ⟨up h1, up h2, up h3, fun j lt => up (h4 j lt), fun j lt => up (h5 j lt),
      fun j lt => up (h6 j lt), fun j lt => up (h7 j lt)⟩
  · refine interval (by decide) fun x lo hi => ⟨?_, .inr ?_⟩
    · change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
      exact ⟨Nat.le_trans (by decide) lo, hi.trans (by decide)⟩
    have at_ : (spot 0 + 8).toNat = 0x4000008 := by decide
    rw [at_] at lo hi
    rw [BitVec.toNat_sub, at_]
    omega
  exact moved.body.trans ((spans.body same).trans text)

/-- The example meets the assumptions about the caller and the engine. -/
theorem opened (l : Fits body i input bytes (payToScriptHashScript digest))
    (size : digest.length = 20) (parses : Spend.Parses bytes) (some' : 0 < bytes.length)
    (active : flags.p2sh = true) :
    Opened permissions (Services.library arena) arena.heap issued
      (board true body i input bytes (payToScriptHashScript digest) flags) site
      (opening body i input bytes (payToScriptHashScript digest) flags) 1024 0 0xc000
      (word bytes.length) 0x9000 (word (payToScriptHashScript digest).length) bytes digest := by
  have right := Spend.scriptHash_parses size
  have long : (payToScriptHashScript digest).length = 23 := by simp [payToScriptHashScript, size]
  have small := l.sigSmall
  have sigFit : (0xc000 : Word).toNat + bytes.length ≤ 0xf000 := by
    change 0xc000 + _ ≤ _
    omega
  have pkFit : (0x9000 : Word).toNat + (payToScriptHashScript digest).length ≤ 0xc000 := by
    rw [long]
    decide
  have sigLow : Low 0xc000 bytes.length := .inl ⟨by decide, by omega⟩
  have pkLow : Low 0x9000 (payToScriptHashScript digest).length := .inl ⟨by decide, by omega⟩
  have first {a : Word} {n : Nat} (low : a.toNat + n ≤ 0x4000000) (j : Nat) (lt : j < n) :
      start body i input bytes (payToScriptHashScript digest) (a + word j) =
        Spend.TxFixture.memory body i input bytes (payToScriptHashScript digest) segments
          (a + word j) := by
    refine ite_eq_left ?_
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact {
    world := board_world l parses right active (by decide) (by decide)
    runtime := {
      image := hash_image l
      calls := Services.spends usable
      steady := Services.steady arena
      guard := guard_held.mono fun _ => issued_lasting
      canonical := by decide
      deep := by decide }
    fields := board_holds
    callback := board_word (k := 54) (by decide)
    fresh := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, (by decide : 2 = RV64.Execute.scriptCount 0), rfl⟩,
      ⟨rfl, rfl, rfl⟩, .inl rfl, some', rfl, rfl, rfl⟩
    limit := rfl
    clean := by
      change (flagWord flags).getLsbD 5 = false
      cases flags
      decide +revert +kernel
    saved := rfl
    unlocking := board_input l sigLow small parses fun j lt =>
      (first (sigFit.trans (by decide)) j lt).trans (Spend.SplitFixture.unlockingWith l.front j lt)
    locking := board_input l pkLow l.pkSmall right fun j lt =>
      (first (pkFit.trans (by decide)) j lt).trans (Spend.SplitFixture.lockingWith l.front j lt)
    texts := ⟨sigLow.held.mono fun _ h => issued_lasting h.2,
      pkLow.held.mono fun _ h => issued_lasting h.2⟩
    size := size
    short := small
    list := by
      have at_ : (spot 55).toNat = 0x40001b8 := by decide
      change Span _ (spot 55) 48 ∧ Span _ (spot 55) 48
      refine ⟨interval (by decide) fun x lo hi => ?_, interval (by decide) fun x lo hi => .inr ?_⟩
      · change 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47
        exact ⟨Nat.le_trans (by decide) lo, hi.trans (by decide)⟩
      change (spot 55).toNat ≤ _ at lo
      change _ < (spot 55).toNat + _ at hi
      omega
    second := by
      refine ⟨?_, ?_, ?_⟩
      · exact board_word (k := 58) (by decide)
      · exact board_word (k := 59) (by decide)
      exact board_word (k := 60) (by decide) }

/-- The example meets the assumptions about the signature check. -/
theorem signer (l : Fits ctx.tx.body i input sig pk) (index : ctx.index = i)
    (small : redeem.data.length ≤ 520) (short : signature.data.length ≤ 520) :
    Signer permissions (Services.library arena) arena.heap issued
      (board true ctx.tx.body i input sig pk flags) site (opening ctx.tx.body i input sig pk flags)
      flags ctx redeem.data signature.data 1024 0 32 0 0 (2 ^ 25) := by
  obtain ⟨spans, sized, _, same⟩ := transaction (mark := true) (flags := flags) l
  have holds := board_holds (body := ctx.tx.body) (i := i) (input := input) (sig := sig) (pk := pk)
    (flags := flags)
  exact {
    calls := Services.calls usable le_rfl
    image := (image l).now (lasting_frame l) fun _ => issued_lasting
    deep := by decide
    signs := {
      mask := (congrArg (readLE _ · 4) (BitVec.add_zero _).symm).trans
        (holds (0, 4, flagWord flags) (by simp [opening]))
      tx := spans
      sized := sized
      body := same
      indexAt := (board_word (k := 9) (by decide)).trans (by rw [index]; rfl)
      valid := by
        have few : ctx.index < ctx.tx.body.inputs.val.length := index ▸ l.complete.valid
        rw [← same, Spend.TxRead.body_inputs] at few
        exact few
      cache := board_word (k := 11) (by decide)
      cached := board_cached }
    before := fun q mem => holds q (PayToHash.fixed_sub _ rfl rfl q mem)
    cost := fun q cur heap vm _ tx =>
      cost_small (vm ▸ tx) l.bounds (small.trans (by decide)) short }

/-- The caller of the example has called Execute. -/
theorem arrived : PayToHash.Called site (arriving mark body i input sig pk flags f) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, board_back⟩

/-- The arena has room for the whole run. -/
theorem board_room :
    arena.heap.room (board true body i input sig pk flags) = 8 * (0xf1fff800000 - 6070) := by
  change 8 * (0xf1fff800000 - arena.used _) = _
  rw [board_used]

private theorem charge_le (n : Nat) : arena.heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

private theorem reached_le {n : Nat} (few : n ≤ 1000) :
    PayToHash.reached arena.heap 0 n ≤ 2 ^ 20 := by
  have c := charge_le
  have c1 := c 24
  have c2 := c (24 * n)
  have c3 := c 20
  have c4 := c 1
  have c5 := c 96
  unfold PayToHash.reached PayToHash.Tail.switchCost
  omega

/-- btcd's Execute agrees with the Script rule on the example, without any
assumption about the machine. The spend is any spend of a P2SH output around a
key script by nonempty data pushes that fits in the example. -/
theorem hash_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes)
    (right : coin.output.scriptPubKey.code.val = payToScriptHashScript digest)
    (size : digest.length = 20) (active : flags.p2sh = true)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (seq : PushSequence bytes (prior ++ [signature, redeem])) (few : prior.length ≤ 899)
    (lock : KeyScript redeem.data push) (small : bytes.length ≤ 10000) :
    Served permissions (Services.library arena) (Verdict site (scriptCheck flags coins i tx))
      (arriving true tx.body i input bytes (payToScriptHashScript digest) flags f) := by
  have l := fits_of (pk := payToScriptHashScript digest) bounds selected left small
    (by simp [payToScriptHashScript, size])
  have some' : 0 < bytes.length := by
    refine List.length_pos_iff.mpr fun none => ?_
    simpa using seq.nil_iff.mp none
  refine PayToHash.agree_scriptHashKey (opened l size seq.parses some' active)
    (signer (ctx := ⟨coins.map Coin.output, i, tx⟩) l rfl (seq.bounds redeem (by simp)).2
      (seq.bounds signature (by simp)).2) ordered selected spent left right active allowed seq few
        lock ?_ arrived rfl
  have := reached_le (n := prior.length + 2) (by omega)
  have := charge_le 24
  rw [board_room]
  omega

/-- The same for P2SH around a key-hash script. -/
theorem hash_pair_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = bytes)
    (right : coin.output.scriptPubKey.code.val = payToScriptHashScript digest)
    (size : digest.length = 20) (active : flags.p2sh = true)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (seq : PushSequence bytes (prior ++ [signature, pub, redeem])) (few : prior.length ≤ 898)
    (lock : redeem.data = payToPubKeyHashScript inner) (width : inner.length = 20)
    (small : bytes.length ≤ 10000) :
    Served permissions (Services.library arena) (Verdict site (scriptCheck flags coins i tx))
      (arriving true tx.body i input bytes (payToScriptHashScript digest) flags f) := by
  have l := fits_of (pk := payToScriptHashScript digest) bounds selected left small
    (by simp [payToScriptHashScript, size])
  have some' : 0 < bytes.length := by
    refine List.length_pos_iff.mpr fun none => ?_
    simpa using seq.nil_iff.mp none
  have helper : Linked permissions issued
      (board true tx.body i input bytes (payToScriptHashScript digest) flags)
      (btcdAMD64DupNBase, btcdAMD64DupN) :=
    (linked l (by simp [code, hashing])).later (lasting_frame l) fun _ => issued_lasting
  refine PayToHash.agree_scriptHashKeyHash (opened l size seq.parses some' active)
    (signer (ctx := ⟨coins.map Coin.output, i, tx⟩) l rfl (seq.bounds redeem (by simp)).2
      (seq.bounds signature (by simp)).2) helper ordered selected spent left right active allowed
        seq few lock width ?_ arrived rfl
  have := reached_le (n := prior.length + 3) (by omega)
  have := charge_le 24
  have := charge_le 20
  have := charge_le 1
  have := charge_le 21
  rw [board_room]
  unfold PayToHash.errorCost
  omega

end BtcLean.Impl.ISA.X86.Model
