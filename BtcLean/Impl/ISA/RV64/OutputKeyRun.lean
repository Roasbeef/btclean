import BtcLean.Impl.ISA.RV64.OutputKey
import BtcLean.Impl.ISA.RV64.TweakHashRun

/-!
  # The Taproot output key of btcd on RV64

  This module joins the blocks of TaprootOutputKey with the parser of the key,
  the proved tweak hash and the curve arithmetic.

  Checked claims:
  * For a key and a root of 32 bytes the function returns the BIP341 output key
    and its parity. It returns an error exactly if there is no output key.
  * It changes only its result area, its spill slots, the unused stack and
    free heap memory.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The heap that the output key takes at most. -/
def keyCost (H : GoHeap) (fee : Nat) : Nat := fee + pairCost H fee + fee

/-- What the caller knows after the call. -/
def Keyed (p : Permissions) (H : GoHeap) (key : Option (Bool × List UInt8)) (cost : Nat)
    (s t : State) : Prop :=
  Back s t ∧ TweakReply 8 key (s.regs 2) t ∧
    GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 80)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link src : Word}
  {D depth e fee cost most top slots len n i o : Nat} {I : Word → Prop} {start first m : Memory}
  {s u : State} {l : Fields} {key left right : List UInt8} {r : Nat → Word}

/-- An input of the routine is a slice for a callee. -/
theorem inputSlice (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (data : Span (fun x => p.readable x ∧ I x) src key.length) (stack : u.regs 2 = sp)
    (deep : e ≤ depth) (fits : slots ≤ top) (ptr : u.regs i = src)
    (size : u.regs (i + 1) = word key.length) (room : key.length ≤ (u.regs (i + 2)).toNat)
    (bytes : ShaReply.argument start src (word key.length) = key) :
    SliceArg p H ⟨u.regs 2, e, slots⟩ m (u.regs i) (u.regs (i + 1)) (u.regs (i + 2)) key := by
  rw [ptr, stack]
  refine ⟨size, room, (Source.input f (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)).enter f
    deep fits, ?_⟩
  rw [size]
  refine (f.argument ?_).trans bytes
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := data.1; omega)]
  exact data.mono fun _ h => h.2

/-- After the curve arithmetic the function copies the key and returns. -/
theorem keyFinish (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 314) l cost s) (at_ : (0, 8, link) ∈ l)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => t.pc = link ∧ t.regs 2 = sp + 128 ∧ t.regs 27 = g ∧
      t.regs 10 = s.regs 10 ∧ t.regs 11 = s.regs 11 ∧
      ShaReply.argument t.mem (sp + word 136) 32 = ShaReply.argument s.mem (sp + word 40) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 216⟩ g I start first keyArea [] cost t.mem := by
  have h := h.forget (l' := [(0, 8, link)]) (by simpa using at_)
  refine (keyFetch code h).next fun t ⟨ht, t8, t7, t6, tm, tr⟩ => ?_
  refine (ht.moved (code.part 324 (by decide) (by decide) (by decide +kernel)) ByteLoop.roundLocal
    t8 t7 t6 (.inr (by decide)) (by decide) (of_decide_eq_true rfl) (by decide) (by decide)).next
    fun u ⟨hu, one, ur⟩ => ?_
  refine (keyResult code hu).next fun v ⟨hv, v8, v7, v6, vm, vr⟩ => ?_
  have hv := hv.forget (l' := [(0, 8, link)]) (by simp)
  refine (hv.moved (code.part 406 (by decide) (by decide) (by decide +kernel)) ByteLoop.roundLocal
    v8 v7 v6 (.inr (by decide)) (by decide) (of_decide_eq_true rfl) (by decide) (by decide)).next
    fun w ⟨hw, two, wr⟩ => ?_
  refine (keyLeave code hw (by simp) even).next fun x ⟨pc, x2, x27, x10, x11, xm⟩ =>
    ⟨x, .refl, pc, x2, x27, ?_, ?_, ?_, ?_⟩
  · exact x10.trans ((wr 10 (by decide) (by decide) (by decide)).trans ((vr 10 (by decide)
      (by decide)).trans ((ur 10 (by decide) (by decide) (by decide)).trans (tr 10 (by decide)
      (by decide)))))
  · exact x11.trans ((wr 11 (by decide) (by decide) (by decide)).trans ((vr 11 (by decide)
      (by decide)).trans ((ur 11 (by decide) (by decide) (by decide)).trans (tr 11 (by decide)
      (by decide)))))
  · rw [xm, two, vm, one, tm]
  rw [xm]
  exact hw.locals.forget (List.forall_mem_nil _)

/-- The function returns the tweaked key. -/
theorem keyRun (tools : TreeTools p lib H I s.mem e fee most) (pc : s.pc = outKey)
    (frame : GoFrame p H ⟨s.regs 2, D, 88⟩ (s.regs 27) I s.mem s.mem)
    (cached : writerAssert.Cached p H s.mem) (deep : 8 ≤ e ∧ e + 304 ≤ D)
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (key : SliceArg p H ⟨s.regs 2, D, 88⟩ s.mem (s.regs 10) (s.regs 11) (s.regs 12) left)
    (root : SliceArg p H ⟨s.regs 2, D, 88⟩ s.mem (s.regs 13) (s.regs 14) (s.regs 15) right)
    (sizes : left.length = 32 ∧ right.length = 32) (some_ : s.regs 10 ≠ 0) (short : 64 ≤ most)
    (room : keyCost H fee ≤ H.room s.mem) :
    Served p lib (Keyed p H (Script.Taproot.tweakPubKey left right) (keyCost H fee) s) s := by
  -- The key and the root become inputs of the function.
  obtain ⟨os, list⟩ : ∃ os, os = [(s.regs 10, left.length), (s.regs 13, right.length)] := ⟨_, rfl⟩
  have wide : GoFrame p H ⟨s.regs 2, D, 88⟩ (s.regs 27) (Among I os) s.mem s.mem :=
    frame.sources fun r mem => by
      simp only [list, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact key.source
      exact root.source
  have tools : TreeTools p lib H (Among I os) s.mem e fee most := tools.widen frame
  have dataA := Among.span (I := I) (os := os) (r := (s.regs 10, left.length)) key.source.1
    (by rw [list]; exact .head _)
  have dataB := Among.span (I := I) (os := os) (r := (s.regs 13, right.length)) root.source.1
    (by rw [list]; exact .tail _ (.head _))
  generalize Among I os = J at *
  have bytesA : ShaReply.argument s.mem (s.regs 10) (word left.length) = left := by
    rw [← key.size]; exact key.bytes
  have bytesB : ShaReply.argument s.mem (s.regs 13) (word right.length) = right := by
    rw [← root.size]; exact root.bytes
  unfold keyCost at room ⊢
  have code := tools.texts (outKey, btcdRV64TaprootOutputKey) (by simp [treeTexts])
  have parser := tools.texts (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey)
    (by simp [treeTexts])
  have curve := tools.texts (btcdRV64TaprootOutputKeyFromTweakBase,
    btcdRV64TaprootOutputKeyFromTweak) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨s.regs 2, D, 88⟩ (s.regs 27) J s.mem s.mem [(8, 80)] [] 0
      s.mem := ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have finish {t : State} {c : Nat} (le : c ≤ fee + pairCost H fee + fee)
      (tpc : t.pc = s.regs 1) (t2 : t.regs 2 = s.regs 2 - word 128 + 128)
      (t27 : t.regs 27 = s.regs 27)
      (reply : TweakReply 8 (Script.Taproot.tweakPubKey left right) (s.regs 2) t)
      (locals : GoLocals writerAssert p H ⟨s.regs 2 - word 128, D - 128, 216⟩ (s.regs 27) J s.mem
        s.mem keyArea [] c t.mem) :
      Keyed p H (Script.Taproot.tweakPubKey left right) (fee + pairCost H fee + fee) s t :=
    ⟨⟨tpc, t2.trans (BitVec.sub_add_cancel _ _), t27⟩, reply,
      ((locals.weaken le).higher (k := 128) (a := ⟨s.regs 2, D, 88⟩) (area := [(8, 80)]) (l := [])
        wide (by dsimp only; omega)).effect⟩
  -- The function clears its result area and parses the key.
  refine .block (keyEnter code base (by omega) pc rfl rfl rfl) fun t ⟨ht, t5, t6, tr⟩ => ?_
  refine .block (ht.wiped (code.part 68 (by decide) (by decide) (by decide +kernel)) t5 t6
    (of_decide_eq_true rfl) (by decide) (by decide)) fun u ⟨hu, ur⟩ => ?_
  refine .block (keyParse code hu) fun v ⟨hv, v1, vm, vr⟩ => ?_
  have args (k : Nat) (low : 10 ≤ k := by decide) (high : k ≤ 15 := by decide) :
      v.regs k = s.regs k :=
    (vr k low high).trans ((ur k (by omega)).trans (tr k low high))
  have grown := hv.locals.effect.grown
  refine (tools.keys.key J s.mem left v (hv.enter parser v1 (by decide) (by omega) (by decide))
    (inputSlice hv.locals.frame dataA hv.stack (by omega) (by decide) (args 10)
      ((args 11).trans key.size) (by rw [args 12]; exact key.room) bytesA)
    (by omega) (fun _ => by rw [args 10]; exact some_) (by have := grown.room; omega)).run
    fun w ⟨back, parsed, effect⟩ => ?_
  have hw := hv.reply v1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  by_cases bad : w.regs 11 = 0
  · -- The function hashes the key and the root.
    refine .block (keyHash code hw bad) fun t ⟨ht, t1, tm, tr⟩ => ?_
    have grown := ht.locals.effect.grown
    have inner := ht.locals.frame
    refine (tweakRun (D := D - 128) (tools.now inner) ht.pc (by
        rw [ht.stack, ht.thread]
        exact (inner.enter (d := D - 128) (top := 88) (Nat.le_refl _)
          (by dsimp only; decide)).rebase) ht.locals.cached (by omega) (by rw [t1]; decide)
      (inputSlice inner dataA ht.stack (Nat.le_refl _) (by decide) (tr 10 (by decide) (by decide))
        ((tr 11 (by decide) (by decide)).trans key.size)
        (by rw [tr 12 (by decide) (by decide)]; exact key.room) bytesA)
      (inputSlice inner dataB ht.stack (Nat.le_refl _) (by decide) (tr 13 (by decide) (by decide))
        ((tr 14 (by decide) (by decide)).trans root.size)
        (by rw [tr 15 (by decide) (by decide)]; exact root.room) bytesB)
      sizes short (by have := grown.room; omega)).bind fun u ⟨back, hash, effect⟩ => ?_
    have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    rw [ht.stack] at hash
    -- The function moves the hash to the argument area.
    refine RV64.Served.block (keyTake code hu) fun v ⟨hv, v8, v7, v6, vm, _⟩ => ?_
    refine RV64.Served.block (hv.moved (code.part 150 (by decide) (by decide) (by decide +kernel))
      ByteLoop.roundLocal v8 v7 v6 (.inr (by decide)) (by decide) (of_decide_eq_true rfl)
      (by decide) (by decide)) fun w ⟨hw, one, _⟩ => ?_
    refine RV64.Served.block (keyGive code hw) fun x ⟨hx, x8, x7, x6, xm, _⟩ => ?_
    have hx := hx.forget (l' := keyFields (s.regs 1) s.regs) fun q mem =>
      List.mem_append_right _ mem
    refine RV64.Served.block (hx.moved (code.part 232 (by decide) (by decide) (by decide +kernel))
      ByteLoop.roundLocal x8 x7 x6 (.inl (by decide)) (by decide) (of_decide_eq_true rfl)
      (by decide) (by decide)) fun y ⟨hy, two, _⟩ => ?_
    -- The function calls the curve arithmetic.
    refine RV64.Served.block (keyCurve code hy (r := s.regs) (link := s.regs 1) fun q mem =>
      List.mem_append_right _ mem) fun z ⟨hz, z1, zm, z10, z11, z12⟩ => ?_
    have grown := hz.locals.effect.grown
    refine (tools.calls.tweak J s.mem left (Script.Taproot.tapTweak left right) z
      (hz.enter curve z1 (by decide) (by omega) (by decide))
      (inputSlice hz.locals.frame dataA hz.stack (by omega) (by decide) z10
        (z11.trans key.size) (by rw [z12]; exact key.room) bytesA)
      (by rw [hz.stack, zm]; exact two.trans ((congrArg (ShaReply.argument · _ _) xm).trans
        (one.trans ((congrArg (ShaReply.argument · _ _) vm).trans hash))))
      (by omega) (fun _ => by rw [z10]; exact some_) (by have := grown.room; omega)).run
      fun t ⟨back, reply, effect⟩ => ?_
    have ht := hz.reply z1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
    refine .block (keyFinish code ht (by simp) even) fun u ⟨upc, u2, u27, u10, u11, bytes, locals⟩
      =>
      .done (finish (by omega) upc u2 u27 ?_ locals)
    rw [hz.stack] at reply
    rw [tweakPubKey_eq]
    refine ⟨fun none => by rw [u11]; exact reply.1 none, fun odd out some => ?_⟩
    obtain ⟨r11, r10, got⟩ := reply.2 odd out some
    refine ⟨u11.trans r11, by rw [u10]; exact r10, ?_⟩
    rw [show s.regs 2 + word 8 = s.regs 2 - word 128 + word 136 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact bytes.trans got
  · -- The key does not parse.
    refine .block (keyFail code hw bad (by simp) even) fun u ⟨upc, u2, u27, u11, um⟩ =>
      .done (finish (c := 0 + fee) (by omega) upc u2 u27 ?_
        (by rw [um]; exact hw.locals.forget (List.forall_mem_nil _)))
    have none : Script.Taproot.tweakPubKey left right = none := by
      rw [tweakPubKey_eq]
      refine tweaked_none _ ?_
      have no : Schnorr.keyParses left ≠ true := fun yes => bad (parsed.mpr yes)
      simpa [Schnorr.keyParses, sizes.1, Secp256k1.parseXOnly] using no
    rw [none]
    exact ⟨fun _ => by rw [u11]; exact bad, fun _ _ no => by cases no⟩

end BtcLean.Impl.ISA.RV64.Taproot
