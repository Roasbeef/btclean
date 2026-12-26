import BtcLean.Impl.ISA.X86.PayToHashSigns
import BtcLean.Impl.ISA.X86.PayToHashSteps

/-!
  # CHECKSIG in the redeem script of a P2SH spend on x86-64

  Checked claims:
  * From the call of Step at CHECKSIG every run follows the Script rule for one
    signature check. If the rule has an answer, it replaces the signature and
    the key on the stack. Otherwise Execute returns an error.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.Spend (checkSigAnswer derFault)
open BtcLean.Impl.ISA.Spend.TxRead (body)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (World Site Cursor Since Passed Ready Entered opcodeArea
  opcodeWrites
  checkSigCall)
open BtcLean.Impl.ISA.X86.NewEngine (child)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items Pushed written opcodeCost)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {list : Word}
  {d fee shaFee checkFee askFee budget : Nat} {I J : Word → Prop} {start : Memory} {k : Site}
  {c : Cursor} {t : State} {flags : Script.Flags} {ctx : SpendContext} {sig key : List UInt8}
  {xs : List (List UInt8)}

/-- The third script of the list is the selected one, and there is neither a
separator nor a witness program. -/
structure Third (p : Permissions) (I : Word → Prop) (vm list : Word) (c : Cursor) (m : Memory) :
    Prop where
  /-- The address of the list. -/
  table : readLE m (vm + 128) 8 = list
  /-- No OP_CODESEPARATOR ran. -/
  separator : readLE m (vm + 168) 8 = 0
  /-- There is no witness program. -/
  legacy : readLE m (vm + 392) 8 = 0
  /-- The third entry of the list. -/
  slot : Span p.readable (list + 48) 24 ∧ Span I (list + 48) 24
  /-- It is aligned. -/
  even : (list + 48).toNat % 8 = 0
  /-- It is the slice of the script. -/
  header : RV64.NewEngine.SliceAt m (list + 48) c.data (word c.bytes.length) c.cap
  /-- The script is an input. -/
  text : Span I c.data c.bytes.length

/-- The list and the script do not change. -/
theorem Third.along {vm : Word} {m heap : Memory} {cost : Nat} (h : Third p I vm list c m)
    (t : Trail p H vm I J cost m heap) : Third p J vm list c heap := by
  have slot (off : Nat) (fits : off + 8 ≤ 24) :
      readLE heap (list + 48 + word off) 8 = readLE m (list + 48 + word off) 8 :=
    Taproot.read_kept (P := fun x => heap x = m x) (fun _ h => h)
      ((h.slot.2.field off 8 fits).mono t.same)
  obtain ⟨one, two, three⟩ := h.header
  exact
    { table := (t.engine 128 8 (by decide) (by decide) (by decide) (by decide)).trans h.table
      separator := (t.engine 168 8 (by decide) (by decide) (by decide) (by decide)).trans
        h.separator
      legacy := (t.engine 392 8 (by decide) (by decide) (by decide) (by decide)).trans h.legacy
      slot := ⟨h.slot.1, h.slot.2.mono t.more⟩
      even := h.even
      header := ⟨(slot 0 (by decide)).trans one, (slot 8 (by decide)).trans two,
        (slot 16 (by decide)).trans three⟩
      text := h.text.mono t.more }

/-- The premises on the stack for fewer inputs. -/
theorem _root_.BtcLean.Impl.ISA.X86.OpCheckSig.Items.fewer {a : StackArea} {m : Memory}
    {vm main : Word} {n cap : Nat} (h : Items p H a J m vm main n cap) (more : ∀ x, I x → J x) :
    Items p H a I m vm main n cap :=
  { h with
    count := { h.count with apart := fun x mem => h.count.apart x (more x mem) }
    slot := { h.slot with apart := fun x mem => h.slot.apart x (more x mem) } }

/-- The loop runs CHECKSIG on the signature and the key at the top. -/
theorem check_step (h : Ready p H J k c t) (on : On p J k c (xs ++ [sig, key]) t.mem)
    (calls : OpCheckSig.Calls p lib H d fee shaFee checkFee askFee I start) (steady : Steady lib)
    (image : OpCheckSig.Image p I start) (more : ∀ x, I x → J x)
    (same : ∀ x, I x → t.mem x = start x) (guard : Span I (k.g + 16) 8)
    (deep : 2400 + d ≤ k.depth) (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (few : xs.length < 999) (op : c.bytes[c.pos]'h.step.remaining.1 = 172)
    (canonical : k.ra.toNat < 2 ^ 47) (signs : Signs p H J k.vm flags ctx t.mem)
    (index : c.index = 2) (third : Third p J k.vm list c t.mem)
    (short : key.length ≤ 520 ∧ sig.length ≤ 520)
    (cost : ∀ q cur heap, q.vm = k.vm → cur.sep = 0 → body heap (k.vm + 8) = ctx.tx.body →
      opcodeCost H fee shaFee checkFee askFee q cur c.bytes sig heap ≤ budget)
    (heap : budget ≤ H.room t.mem) :
    Served p lib (fun u => match checkSigAnswer flags ctx .base c.bytes sig key with
      | .ok bit => Went p H J k
          { c with pos := c.pos + 1, items := xs.length + 1, count := c.count + 1 }
          (xs ++ [Bool.item bit]) budget t.mem u
      | .error _ => Final k false u) t := by
  have size : c.items = xs.length + 2 := by simpa using on.1
  refine .block (h.handle checkSigCall bound charge (by omega) op).2 fun v at_ => ?_
  have stack := at_.on on
  have upper : Held p J k.main v.mem (xs.length + 1) key := by
    simpa using stack (xs.length + 1) (by simp)
  have lower : Held p J k.main v.mem xs.length sig := by simpa using stack xs.length (by simp)
  have signs := signs.along at_.since.trail
  have third := third.along at_.since.trail
  obtain ⟨pk, pkCap, keyHead, keyCap, keyRead, keySpan, keyBytes⟩ := upper
  obtain ⟨sg, sgCap, sigHead, sigCap, sigRead, sigSpan, sigBytes⟩ := lower
  obtain ⟨-, sp, thread, -, -, -, r6⟩ := at_.step.entry
  have still (x : Word) (mem : I x) : v.mem x = start x :=
    (at_.since.frame.same x (more x mem)).trans (same x mem)
  have frame := back at_.world.frame guard more still
  have code := image.code (btcdAMD64OpcodeCheckSigBase, btcdAMD64OpcodeCheckSig)
    (by simp [OpCheckSig.texts])
  have enter := enter_back (at_.enter (n := k.depth - 200) (slots := 48)
    ⟨code.1, code.2.1.mono more, code.now frame⟩ (by decide) (by omega) (by decide))
    (thread ▸ guard) more still
  have items := at_.items (n := xs.length) (by omega)
  have grown := at_.since.grown.room
  let q : Args := ⟨pk, pkCap, sg, sgCap, k.vm⟩
  let cur : RV64.SigParse.Cursor := ⟨list, 3, 2, c.data, c.cap.toNat, 0⟩
  refine ((OpCheckSig.opcode_run (q := q) (cur := cur) (script := c.bytes) (key := key) (sig := sig)
    (flags := flags) (ctx := ctx) enter calls image (by omega) r6 (items.fewer more) (by omega)
    (at_.count size) ?_ keyHead sigHead ?_ rfl ?_).fsBase steady).bind
    fun u ⟨⟨ret, answer, effect⟩, seg⟩ => ?_
  · exact .owned (at_.items (n := xs.length + 1) (by omega)).slot
  · intro heap effect
    rw [sp] at effect ⊢
    have wide := effect.mono (qs := opcodeWrites k.old k.vm k.main xs.length) fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, .head _, .refl _⟩
      exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩
    obtain ⟨kept, world, script⟩ := at_.world_after (d := xs.length) (by omega) wide
    obtain ⟨-, inputs, -⟩ := at_.world.survives (d := xs.length) (by omega) wide
    have trail : Trail p H k.vm J J 0 v.mem heap :=
      ⟨fun _ mem => mem, inputs, wide.grown, fun off n fits _ gap _ => kept.engine off n fits gap,
        wide.cached⟩
    have signs := signs.along trail
    have third := third.along trail
    obtain ⟨idx, cnt, -, -, tap, -⟩ := at_.step.context
    have record : cur.record = list + 48 := by
      change list + word 2 * 24 = list + 48
      rw [show word 2 * 24 = (48 : Word) by decide]
    have cap : word cur.cap = c.cap := by simp [cur, word]
    have area := world.opcode.enter (d := k.depth - 200) (top := 48) le_rfl
      (show 48 ≤ 512 by decide)
    refine ⟨signs.given area ((world.object world.engine).enter world.opcode
      (d := k.depth - 200) (top := 48) le_rfl (show 48 ≤ 512 by decide)) rfl rfl
      ⟨third.table, ?_, ?_, third.separator, third.legacy, ?_⟩ ?_ (record ▸ cap ▸ third.header) ?_
      ⟨⟨by change 2 < 3; decide, by change 3 < 2 ^ 63; decide⟩, record ▸ third.even,
        ⟨h.script.fits, h.script.limit⟩, Nat.zero_le _⟩
      (by omega) h.script.valid ?_ ?_ short, signs.body⟩
    · exact (trail.engine 136 8 (by decide) (by decide) (by decide) (by decide)).trans
        (cnt.trans (by rw [index]; rfl))
    · exact (trail.engine 152 8 (by decide) (by decide) (by decide) (by decide)).trans
        (idx.trans index)
    · exact (trail.engine 424 8 (by decide) (by decide) (by decide) (by decide)).trans tap
    · rw [record]
      exact .input area third.slot.1 third.slot.2
    · exact ⟨⟨third.text.1, fun i hi => ((script.access.lookup i hi).2.2.1.2 i hi).2⟩, third.text,
        script.contents⟩
    · exact ⟨rfl, keyCap, ⟨keySpan.1, fun i hi => ⟨keyRead.2 i hi, .inl (keySpan.2 i hi)⟩⟩,
        fun i hi => (inputs _ (keySpan.2 i hi)).trans (keyBytes i hi)⟩
    · exact ⟨rfl, sigCap, ⟨sigSpan.1, fun i hi => ⟨sigRead.2 i hi, .inl (sigSpan.2 i hi)⟩⟩,
        fun i hi => (inputs _ (sigSpan.2 i hi)).trans (sigBytes i hi)⟩
  · have := cost q cur v.mem rfl rfl signs.body
    omega
  change Served p lib _ u
  have effect := effect.weaken (cost q cur v.mem rfl rfl signs.body)
  change OpCheckSig.Returned p H k.vm k.main xs.length flags sig
    (checkSigAnswer flags ctx .base c.bytes sig key) v u at answer
  cases rule : checkSigAnswer flags ctx .base c.bytes sig key with
  | ok bit =>
    rw [rule] at answer
    obtain ⟨r0, -, count, pushed⟩ := answer
    exact .block (at_.went checkSigCall stack.left (by omega) (by omega)
      (by unfold Bool.item; split <;> decide) ret seg r0 count (.bool pushed) effect)
      fun _ done => .done done
  | error _ =>
    rw [rule] at answer
    obtain ⟨_, -, ⟨tag, -⟩, -⟩ := answer
    rw [sp] at effect
    exact .block (at_.failed checkSigCall (d := xs.length) (by omega) effect ret seg tag canonical)
      fun w ⟨pc, top, _, _, _, tag, _⟩ => .done ⟨pc, top, tag⟩

end BtcLean.Impl.ISA.X86.PayToHash
