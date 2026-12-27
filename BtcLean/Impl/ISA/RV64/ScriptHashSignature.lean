import BtcLean.Impl.ISA.GoKept
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigStep
import BtcLean.Impl.ISA.RV64.ExecuteOpcodeError
import BtcLean.Impl.ISA.RV64.OpCheckSigArrived
import BtcLean.Impl.ISA.RV64.OpCheckSigEngine
import BtcLean.Impl.ISA.RV64.OpCheckSigOpened
import BtcLean.Impl.ISA.RV64.ScriptHashShared
import BtcLean.Impl.ISA.RV64.ScriptHashSignInputs
import BtcLean.Impl.ISA.RV64.ScriptHashSigned

/-!
  # OP_CHECKSIG in a redeem script on RV64

  Checked claims:
  * In the third script of the engine, the opcode performs one signature check
    of the Script rule, with the redeem script as the script code.
  * After a verdict, the loop is ready for the next opcode.
  * A signature encoding error goes to the caller of Execute.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {post : State → Prop}
  {I : Word → Prop} {m : Memory} {old g vm arr main ra data cap txs : Word}
  {slices : SigParse.Args} {bytes sig key : List UInt8} {flags : Script.Flags}
  {ctx : SpendContext} {step : State} {depth pos d e fee ordinal count budget spent : Nat}
  {witness : Bool} {answer : Except Script.ScriptError Bool} {K : State → Prop}

/-- The call of the opcode in the redeem script. -/
def redeemCall (g vm arr data cap : Word) (slices : SigParse.Args) (index : Nat)
    (w : Bool := false) : OpCheckSig.Call where
  thread := g
  back := btcdRV64DispatchOpcodeBase + 2760
  outer := btcdRV64ExecuteOpcodeBase + 690
  vm := vm
  slices := slices
  cur := ⟨arr, 3, 2, data, cap.toNat, 0⟩
  index := index
  witness := w

/-- OP_CHECKSIG at a byte of the third script, for any answer that the opcode
reaches after the two pops. The proof of the answer may use a property `K` that
every run keeps. -/
theorem signatureStepBy (makes : GoType.Makes p lib H e)
    (keeps : ∀ s (P : State → Prop), K s → Served p lib P s →
      Served p lib (fun t => P t ∧ K t) s) (start : K step)
    (w : World p H I m old g vm arr main depth) (deep : 1232 + e ≤ depth)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (Wide H I old) m old vm main ra g data 2 bytes pos
      cap.toNat (d + 2)
      ordinal count step)
    (bound : d + 2 ≤ 1000) (limit : count < 201) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length) (byte : bytes[pos] = 172)
    (images : OpCheckSig.Images p H I old S V E (checkArea old depth) g m)
    (depths : OpCheckSig.Depths p H S V E (checkArea old depth))
    (inputs : SignInputs p V I old vm txs flags ctx m step.mem witness)
    (scripts : readLE step.mem (vm + word 128) 8 = arr ∧ readLE step.mem (vm + word 136) 8 = 3 ∧
      readLE step.mem (vm + word 152) 8 = 2 ∧ readLE step.mem (vm + word 168) 8 = 0)
    (list : Span I arr 96 ∧ Span p.readable arr 96 ∧ arr.toNat % 8 = 0 ∧
      NewEngine.SliceAt m (arr + 48) data (word bytes.length) cap)
    (keyItem : NewEngine.SliceAt step.mem (StackPush.slot main (d + 1)) slices.key (word key.length)
      (word slices.keyCap))
    (sigItem : NewEngine.SliceAt step.mem (StackPush.slot main d) slices.sig (word sig.length)
      (word slices.sigCap))
    (keyRead : Span I slices.key key.length ∧ Span p.readable slices.key key.length ∧
      ∀ i (hi : i < key.length), m (slices.key + word i) = key[i].toBitVec)
    (sigRead : Span I slices.sig sig.length ∧ Span p.readable slices.sig sig.length ∧
      ∀ i (hi : i < sig.length), m (slices.sig + word i) = sig[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ slices.sigCap ∧ slices.sigCap < 2 ^ 63) ∧
      key.length ≤ slices.keyCap ∧ slices.keyCap < 2 ^ 63)
    (bill : ∀ heap, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      spent + H.charge 1 ≤ budget)
    (check : ∀ t, K t → GoFrame p H (checkArea old depth) g I m t.mem →
      Spend.TxRead.body t.mem (vm + 8) = ctx.tx.body →
      (∀ off k, off + k ≤ 104 ∨ 384 ≤ off ∧ off + k ≤ 440 →
        readLE t.mem (vm + word off) k = readLE step.mem (vm + word off) k) →
      OpCheckSig.Entry (checkArea old depth).sp
        (redeemCall g vm arr data cap slices ctx.index witness) sig.length t →
      OpCheckSig.Env p H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index witness) flags bytes sig key t.mem →
      OpCheckSig.Slots (checkArea old depth).sp
        (redeemCall g vm arr data cap slices ctx.index witness) key.length sig.length t.mem →
      OpCheckSig.Frame p H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index witness) bytes sig key →
      spent + H.charge 1 ≤ H.room t.mem →
      Served p lib (OpCheckSig.Answered p H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index witness) flags bytes sig key answer spent
        t.mem) t)
    (room : budget ≤ H.room m) (even : ra &&& ~~~1 = ra)
    (next : ∀ u ptr bit,
      answer = .ok bit →
      Advanced p H I m step.mem old g vm arr main ra data 2 bytes depth
        (pos + 1) cap.toNat (d + 1) ordinal (count + 1) budget d u →
      (bit = true → GoKept p H ⟨base old, depth, 392⟩ I ptr 1 u.mem ∧ u.mem ptr = 1 ∧
        DisjointRead ptr 1 vm 440 ∧ DisjointRead ptr 1 main (24 * 1003)) →
      NewEngine.SliceAt u.mem (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat) →
      Served p lib post u)
    (failed : ∀ u failure err, answer = .error err →
      Spend.derFault flags sig = some failure → u.pc = ra → u.regs 2 = old + 200 →
      u.regs 27 = g → u.regs 10 ≠ 0 → (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post step := by
  have env := w.wide script
  have script1 : ParseInput p (Wide H I old) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => Wide.input
  have valid : ScriptIndex 2 := by
    unfold ScriptIndex
    decide
  refine (keeps _ _ start (Served.block (PushReady.checkSig (r := fun _ => g) ready valid env.held
    env.setup env.images env.parser script1 env.code env.dispatch env.table env.clear env.free
    env.frame env.array bound limit small inside byte) fun h done => .done done)).bind ?_
  rintro h ⟨⟨-, call, at_⟩, held⟩
  obtain ⟨frame1, grown1, w1⟩ := w.stepped at_.kept script
  have low := w1.frame.held.deep
  dsimp only at low
  have kept1 : Core.Heap.Preserved (Around I old) old 296 m h.mem := fun b n span away =>
    at_.kept b n (span.mono fun _ => .inl) away
  have back : HandlerFrame p (Around I old) m old vm main ra g data 2 bytes pos cap.toNat (d + 2)
      ordinal
      count step h := { at_ with kept := kept1 }
  have kept0 : Core.Heap.Preserved I old 296 m h.mem := fun b n span away =>
    at_.kept b n (span.mono fun _ => Wide.input) away
  have back0 : HandlerFrame p I m old vm main ra g data 2 bytes pos cap.toNat (d + 2)
      ordinal
      count step h := { at_ with kept := kept0 }
  have writes : Framed h.mem (storeLE 8 h.mem (vm + 296) (word d)) vm 440 :=
    Framed.write (by decide) fun _ _ _ => rfl
  have frame2 := (frame1.wrote w1.engine writes).1
  have grown2 := wrote_grown w1.frame w1.engine writes
  have w2 := w1.after (w1.frame.wrote w1.engine writes).1 grown2
    (script.rebase frame1.same fun _ => id)
  have kept2 := World.kept frame2
  have roomy := depths.deep
  have fa : GoFrame p H (checkArea old depth) g I _ _ := w2.frame.callee (k := 1232)
    (d := depth - 1232) (top := 1104) (by dsimp only; omega) (by dsimp only; omega) (by decide)
  have fb := frame2.callee (k := 1232) (d := depth - 1232) (top := 1104)
    (by dsimp only; omega) (by dsimp only; omega) (by decide)
  have around := w2.shared (by omega) (front list.1 (by decide))
  have area : (checkArea old depth).depth = depth - 1232 := rfl
  have mine {b : Word} {n : Nat} (span : Span I b n) (read : Span p.readable b n) :
      Span ((checkArea old depth).Input p H (storeLE 8 h.mem (vm + 296) (word d))) b n :=
    ⟨span.1, fun i hi => (StackArea.Spared.mk (fa.off _ (span.2 i hi))
      (fa.safe _ (span.2 i hi))).input (read.2 i hi)⟩
  have field (off k : Nat) (fits : off + k ≤ 440)
      (a : off + k ≤ 160 ∨ 168 ≤ off ∧ off + k ≤ 176 ∨ 264 ≤ off)
      (b : off + k ≤ 296 ∨ 304 ≤ off) (c : off + k ≤ 376 ∨ 384 ≤ off) :
      readLE (storeLE 8 h.mem (vm + 296) (word d)) (vm + word off) k =
        readLE step.mem (vm + word off) k :=
    ((field_apart (at_ := 296) (size := 8) fits b (by decide)).read_store _ _).trans
      (at_.engine off k fits a b c)
  have text (b : Word) (v : List UInt8) (span : Span I b v.length)
      (read : Span p.readable b v.length)
      (view : ∀ i (hi : i < v.length), m (b + word i) = v[i].toBitVec) :
      SigParse.Bytes p H (checkArea old depth) (storeLE 8 h.mem (vm + 296) (word d)) b v :=
    ⟨mine span read, fun i hi => (frame2.same _ (span.2 i hi)).trans (view i hi)⟩
  have whole : Span p.readable data bytes.length :=
    ⟨script.backing.1, fun i hi => by simpa using (script.access.lookup i hi).2.2.1.2 i hi⟩
  have engineAt : Span ((checkArea old depth).Input p H (storeLE 8 h.mem (vm + 296) (word d)))
      vm 440 :=
    ⟨around.engine.1, fun i hi => (around.engine.2 i hi).input (w2.engine.read.2 i hi)⟩
  have record : arr + word 2 * 24 = arr + 48 := by rw [word]; simp
  have tables := w.env.parser.afterTables script.outside (Around.kept kept2)
  have third := list.2.2.2
  simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at third
  have third' (off : Nat) (fits : off + 8 ≤ 96) :
      readLE (storeLE 8 h.mem (vm + 296) (word d)) (arr + word off) 8 =
        readLE m (arr + word off) 8 := frame2.read (list.1.field off 8 fits)
  have cursor : (redeemCall g vm arr data cap slices ctx.index witness).cur.At p H
      (checkArea old depth)
      vm bytes (storeLE 8 h.mem (vm + 296) (word d)) := by
    refine ⟨engineAt.field 128 48 (by decide),
      ⟨(field 128 8 (by decide) (by decide) (by decide) (by decide)).trans scripts.1,
        (field 136 8 (by decide) (by decide) (by decide) (by decide)).trans scripts.2.1⟩,
      ⟨(field 152 8 (by decide) (by decide) (by decide) (by decide)).trans scripts.2.2.1,
        (field 168 8 (by decide) (by decide) (by decide) (by decide)).trans scripts.2.2.2⟩,
      ?_, ?_, text _ _ script.backing whole script.contents⟩
    · change Span _ (arr + word 2 * 24) 24
      rw [record]
      exact (mine list.1 list.2.1).field 48 24 (by decide)
    · change readLE _ (arr + word 2 * 24) 8 = data ∧ readLE _ (arr + word 2 * 24 + 8) 8 = _ ∧
        readLE _ (arr + word 2 * 24 + 16) 8 = word cap.toNat
      rw [record]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact ⟨(third' 48 (by decide)).trans third.1, (third' 56 (by decide)).trans third.2.1,
        (third' 64 (by decide)).trans (third.2.2.trans (by simp [word]))⟩
  obtain ⟨given, same⟩ := images.env_at (c := redeemCall g vm arr data cap slices ctx.index witness)
    (flags := flags) (txs := txs) around kept2
    ((field 0 4 (by decide) (by decide) (by decide) (by decide)).trans inputs.flags)
    (fun k => by
      have h := (field (8 + 8 * k.val) 8 (by omega) (by omega) (by omega) (by omega)).trans
        (inputs.copied k)
      rwa [show vm + word (8 + 8 * k.val) = vm + 8 + BitVec.ofNat 64 (8 * k.val) by
        rw [word, BitVec.ofNat_add, BitVec.add_assoc]
        rfl] at h)
    ((field 72 8 (by decide) (by decide) (by decide) (by decide)).trans inputs.index)
    (field 88 8 (by decide) (by decide) (by decide) (by decide)) inputs.cache
    ⟨inputs.route.1.kept fun off at_ => field off 8 (by omega) (by omega) (by omega) (by omega),
      (field 424 8 (by decide) (by decide) (by decide) (by decide)).trans inputs.route.2⟩
    tables w2.engine.read aligned.1 cursor inputs.spans inputs.aligned inputs.sized
    (text _ _ keyRead.1 keyRead.2.1 keyRead.2.2) (text _ _ sigRead.1 sigRead.2.1 sigRead.2.2)
  have good : OpCheckSig.Frame p H S V E (checkArea old depth)
      (redeemCall g vm arr data cap slices ctx.index witness) bytes sig key := {
    place := ⟨⟨fa.aligned, images.guard.2, aligned.1⟩, depths.held, fun t mem =>
      (images.code t (.tail _ (List.mem_append_right _ mem))).2.1⟩
    code := fun t mem => (images.code t (.tail _ (List.mem_append_left _ mem))).2.1
    even := by
      change (btcdRV64DispatchOpcodeBase + 2760) &&& ~~~1 = btcdRV64DispatchOpcodeBase + 2760
      decide +kernel
    deep := depths.deep
    hash := depths.hash
    top := depths.top
    fits := by
      refine ⟨⟨(by decide : 2 < 3), by change 3 < 2 ^ 63; decide⟩, ?_, ⟨script.fits, script.limit⟩,
        Nat.zero_le _⟩
      change (arr + word 2 * 24).toNat % 8 = 0
      have := list.2.2.1
      rw [record, BitVec.toNat_add]
      change (arr.toNat + 48) % _ % 8 = 0
      omega
    small := by omega
    limit := sizes
    caps := caps }
  have engine2 := w2.engine.callee w2.frame (k := 1232) (d := depth - 1232) (top := 1104)
    (by dsimp only; omega) (by dsimp only; omega)
  have items2 := w2.items.callee w2.frame (k := 1232) (d := depth - 1232) (top := 1104)
    (by dsimp only; omega) (by dsimp only; omega)
  have stack := (pushStackOfReturn (r := fun _ => g) env.held env.setup script1 env.free env.clear
    env.frame
    env.array).atDepth (i := d) (by omega)
  have nip := images.code _ (.head _)
  have type := images.data (btcdRV64TrueTypeBase, btcdRV64TrueType) (.tail _ (.head _))
  have itemsIn : Span ((checkArea old depth).Input p H (storeLE 8 h.mem (vm + 296) (word d))) main
      (24 * 1003) :=
    ⟨around.items.1, fun i hi => (around.items.2 i hi).input (w2.items.read.2 i hi)⟩
  have slotAt {j : Nat} {b len k : Word} (lt : j < 1003)
      (h' : NewEngine.SliceAt step.mem (StackPush.slot main j) b len k) :
      NewEngine.SliceAt h.mem (StackPush.slot main j) b len k := by
    have same (off : Word) (hoff : off.toNat + 8 ≤ 24) := at_.previous j lt off hoff
    exact ⟨(same 0 (by decide)).trans h'.1, (same 8 (by decide)).trans h'.2.1,
      (same 16 (by decide)).trans h'.2.2⟩
  have setup := w.env.setup
  have owned := w.env.held.engine
  have owned0 : Allocated p I old vm 440 :=
    ⟨⟨owned.1.1, owned.1.2.1, owned.1.2.2.mono fun _ no yes => no (.inl yes)⟩, owned.2⟩
  have inner : 24 * d + 24 ≤ 24 * 1003 := by omega
  have ops := OpCheckSig.operands (c := redeemCall g vm arr data cap slices ctx.index witness)
    (a := checkArea old depth) (sig := sig) (key := key) rfl call back0 rfl rfl given good around
    ⟨(nip.after kept0).1, nip.2.1⟩ stack bound (by omega)
    (owned.apart (images.guard.1.mono fun _ h => .inl h.live)) itemsIn
    ⟨slotAt (by omega) keyItem, slotAt (by omega) sigItem⟩
  have topHeader : NewEngine.SliceAt (storeLE 8 h.mem (vm + 296) (word d)) (vm + 288) main (word d)
      1003 := by
    have h0 := (field_apart (vm := vm) (off := 288) (k := 8) (at_ := 296) (size := 8) (by decide)
      (.inl (by decide)) (by decide)).read_store h.mem (word d)
    have h2 := (field_apart (vm := vm) (off := 304) (k := 8) (at_ := 296) (size := 8) (by decide)
      (.inr (by decide)) (by decide)).read_store h.mem (word d)
    have now := at_.header
    simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at now ⊢
    exact ⟨h0.trans now.1, Scan.read_eight _ _ _, h2.trans now.2.2⟩
  have space : OpCheckSig.Room p main (redeemCall g vm arr data cap slices ctx.index witness) d
      (storeLE 8 h.mem (vm + 296) (word d)) := {
    header := topHeader
    space := show d < 1003 by omega
    wide := show 1003 < 2 ^ 31 by decide
    engine := ⟨w2.engine.write, owned.apart setup.protectedFlag⟩
    slot := ⟨w2.items.write.field (24 * d) 24 inner, by
      have := w2.items.read.1
      have := aligned.2
      rw [StackPush.slot, word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, (w.env.held.items.apart (setup.protectedFlag.mono fun _ h =>
        .inl (.inl h))).storeField (24 * d) 24 inner⟩
    barrier := setup.flag.1 }
  have txs' := same.trans inputs.body
  have spent_ := bill _ txs'
  have left := grown1.room
  have left2 := grown2.room
  have served := ops.answered (K := K) (answer := answer) (spent := spent) given good space
    (itemsIn.field (24 * d) 24 inner)
    ⟨mine (type.1.mono fun _ h => h.live) (type.1.mono fun _ h => h.read), fun i hi =>
      (frame2.same _ (type.1.2 i hi).live).trans (type.2 i hi)⟩
    ⟨by omega, by omega⟩
    (show _ ≤ H.room (storeLE 8 h.mem (vm + 296) (word d)) by omega) makes
    (fun run => keeps _ _ held run)
    fun t now entry env slots step => check t now (GoFrame.stepped fb step)
      ((given.tx_after (size := 0) step).1.trans txs')
      (fun off k fits => (step.read (given.engine.field off k (by omega))).trans
        (field off k (by omega) (by omega) (by omega) (by omega))) entry env slots good (by
        have : H.room (storeLE 8 h.mem (vm + 296) (word d)) ≤ H.room t.mem + 0 := step.grown.room
        omega)
  change Served p lib (OpCheckSig.Returned p H _ _ main d flags sig answer _ _) h at served
  refine served.bind fun t returned => ?_
  generalize verdict : answer = result at returned
  have step_ : (dispatchBase old).toNat = (base old).toNat - 176 := by
    rw [dispatch_below, StackArea.below_nat (by omega)]
  have place : (checkArea old depth).sp.toNat = (base old).toNat - 1232 :=
    StackArea.below_nat (by dsimp only; omega)
  have before (x : Word) (gap : 8 ≤ (x - (vm + 296)).toNat) :
      storeLE 8 h.mem (vm + 296) (word d) x = h.mem x := by rw [storeLE, ite_eq_right (by omega)]
  cases result with
  | error err =>
    obtain ⟨failure, broken, rejected⟩ := returned
    have callers := rejected.callers around back.links.1.symm
      (OpCheckSig.frames_apart w.env.frame w.env.clear) owned0
    have ⟨tag, _, _, _⟩ := rejected.outcome
    obtain ⟨v, leave, pc, sp, g', tag', -, mem⟩ := back.fail rejected.pc
      (rejected.stack.trans around.place) rejected.thread tag callers.around w.env.images w.env.code
      w.env.dispatch w.env.frame (front (w.frame.held.base w.frame.held.read)
        (by dsimp only; omega)) w.frame.aligned even
    refine .code leave (failed v failure err verdict broken pc sp g' (by rw [tag']; decide)
      fun x input => ?_)
    rw [mem]
    exact (rejected.step.kept x (fa.safe x input) (fa.off x input)).trans (frame2.same x input)
  | ok bit =>
    have pushed : OpCheckSig.Pushed p H (checkArea old depth) _ main d bit _ _ t := returned
    obtain ⟨rest, grown3, header3, ptr, item3, object⟩ :=
      pushed.seen engine2 items2 apart (by omega) topHeader
    have all := grown2.trans grown3
    refine Served.block (handlerAdvance (reach := 256) (t := t) (h := h) (cost := budget)
      w (by omega) script at_ (e := d) (by omega) apart
      (fun {r heap} eq mapped rsp saved access => ?_)
      (pushed.stack.trans around.place) pushed.thread pushed.nil (fun x mem => ?_)
      ⟨all.live, all.room.trans
        (Nat.add_le_add_left ((Nat.zero_add _).trans_le spent_) _)⟩ ?_ (fun x safe a b c => ?_)
        header3) ?_
    · rw [show t.pc = btcdRV64DispatchOpcodeBase + 2760 from pushed.pc]
      exact leaveSigDispatch mapped w.env.dispatch.2.1 rsp saved (by decide) access
    · have one := length_apart (at_byte (w1.engine.apart x mem))
      exact (rest x (fa.safe x mem) (fa.off x mem) one
        (slot_apart (by omega) (at_byte (w1.items.apart x mem)))).trans (before x one)
    · refine Eq.trans ?_ at_.links.1.symm
      rw [← around.place]
      exact pushed.outer
    · refine (rest x ((safe.deeper (by omega)).grown grown2) ?_ b c).trans (before x b)
      have span := fa.held.write.1
      have floor := fa.held.deep
      have low1 : ((checkArea old depth).sp - word (checkArea old depth).depth).toNat =
          (checkArea old depth).sp.toNat - (depth - 1232) :=
        StackArea.below_nat (by omega)
      have low2 : (dispatchBase old - word 256).toNat = (dispatchBase old).toNat - 256 :=
        StackArea.below_nat (by omega)
      have top1 : (checkArea old depth).top = 1104 := rfl
      have := x.isLt
      have high := safe.high
      unfold StackArea.Off
      rw [BitVec.toNat_sub] at a ⊢
      omega
    rintro u ⟨mem, adv⟩
    refine next u ptr bit verdict adv (fun yes => ?_) (mem ▸ item3)
    obtain ⟨read, one, fresh, live⟩ := object yes
    have free : ∀ i, i < 1 → ¬H.live (storeLE 8 h.mem (vm + 296) (word d)) (ptr + word i) :=
      fun i hi => by
        obtain rfl : i = 0 := by omega
        rwa [show ptr + word 0 = ptr from BitVec.add_zero _]
    rw [mem]
    exact ⟨.fresh w2.frame read free fun i hi => by
      obtain rfl : i = 0 := by omega
      rwa [show ptr + word 0 = ptr from BitVec.add_zero _], one, w2.engine.miss free,
      w2.items.miss free⟩

/-- OP_CHECKSIG at a byte of the redeem script. -/
theorem signatureStep (covers : Digest.Covers p H S e fee)
    (calls : OpCheckSig.Calls p lib H S V E e fee)
    (w : World p H I m old g vm arr main depth) (deep : 1232 + e ≤ depth)
    (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (Wide H I old) m old vm main ra g data 2 bytes pos
      cap.toNat (d + 2)
      ordinal count step)
    (bound : d + 2 ≤ 1000) (limit : count < 201) (small : bytes.length ≤ 10000)
    (inside : pos < bytes.length) (byte : bytes[pos] = 172)
    (images : OpCheckSig.Images p H I old S V E (checkArea old depth) g m)
    (depths : OpCheckSig.Depths p H S V E (checkArea old depth))
    (inputs : SignInputs p V I old vm txs flags ctx m step.mem)
    (scripts : readLE step.mem (vm + word 128) 8 = arr ∧ readLE step.mem (vm + word 136) 8 = 3 ∧
      readLE step.mem (vm + word 152) 8 = 2 ∧ readLE step.mem (vm + word 168) 8 = 0)
    (list : Span I arr 96 ∧ Span p.readable arr 96 ∧ arr.toNat % 8 = 0 ∧
      NewEngine.SliceAt m (arr + 48) data (word bytes.length) cap)
    (keyItem : NewEngine.SliceAt step.mem (StackPush.slot main (d + 1)) slices.key (word key.length)
      (word slices.keyCap))
    (sigItem : NewEngine.SliceAt step.mem (StackPush.slot main d) slices.sig (word sig.length)
      (word slices.sigCap))
    (keyRead : Span I slices.key key.length ∧ Span p.readable slices.key key.length ∧
      ∀ i (hi : i < key.length), m (slices.key + word i) = key[i].toBitVec)
    (sigRead : Span I slices.sig sig.length ∧ Span p.readable slices.sig sig.length ∧
      ∀ i (hi : i < sig.length), m (slices.sig + word i) = sig[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ slices.sigCap ∧ slices.sigCap < 2 ^ 63) ∧
      key.length ≤ slices.keyCap ∧ slices.keyCap < 2 ^ 63)
    (cost : ∀ heap, Spend.TxRead.body heap (vm + 8) = ctx.tx.body →
      OpCheckSig.checkCost H S V E (checkArea old depth)
        (redeemCall g vm arr data cap slices ctx.index) bytes sig heap + H.charge 1 ≤ budget)
    (room : budget ≤ H.room m) (even : ra &&& ~~~1 = ra)
    (next : ∀ u ptr bit,
      Spend.checkSigAnswer flags ctx .base bytes sig key = .ok bit →
      Advanced p H I m step.mem old g vm arr main ra data 2 bytes depth
        (pos + 1) cap.toNat (d + 1) ordinal (count + 1) budget d u →
      (bit = true → GoKept p H ⟨base old, depth, 392⟩ I ptr 1 u.mem ∧ u.mem ptr = 1 ∧
        DisjointRead ptr 1 vm 440 ∧ DisjointRead ptr 1 main (24 * 1003)) →
      NewEngine.SliceAt u.mem (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat) →
      Served p lib post u)
    (failed : ∀ u failure err, Spend.checkSigAnswer flags ctx .base bytes sig key = .error err →
      Spend.derFault flags sig = some failure → u.pc = ra → u.regs 2 = old + 200 →
      u.regs 27 = g → u.regs 10 ≠ 0 → (∀ x, I x → u.mem x = m x) → Served p lib post u) :
    Served p lib post step := by
  refine signatureStepBy (K := fun _ => True) (spent := budget - H.charge 1)
    (answer := Spend.checkSigAnswer flags ctx .base bytes sig key) calls.digest
    (fun _ _ _ run => run.mono fun _ done => ⟨done, trivial⟩) trivial w deep aligned apart script
    ready bound limit small inside byte images depths inputs scripts list keyItem sigItem keyRead
    sigRead sizes caps (fun heap body => by have := cost heap body; omega)
    (fun t _ _ now _ entry env slots frame left => ?_) room even next failed
  have bill := cost _ now
  exact (OpCheckSig.checkSig_linked (ctx := ctx) rfl entry env slots frame script.valid now rfl
    (by
      rw [← Spend.TxRead.body_inputs]
      exact (congrArg (fun b => ctx.index < b.inputs.val.length) now).mpr inputs.valid)
    (by
      change OpCheckSig.checkCost H S V E (checkArea old depth) _ bytes sig t.mem ≤ _
      omega) covers calls).mono fun _ done => done.raise (by
      change OpCheckSig.checkCost H S V E (checkArea old depth) _ bytes sig t.mem ≤ _
      omega)

end BtcLean.Impl.ISA.RV64.ScriptHash
