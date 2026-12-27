import BtcLean.Impl.ISA.X86.OutputKey
import BtcLean.Impl.ISA.X86.TweakHashRun

/-!
  # The Taproot output key of btcd on x86-64

  This module joins the blocks of TaprootOutputKey with the parser of the key,
  the proved tweak hash and the curve arithmetic.

  Checked claims:
  * For a key and a root of 32 bytes the function returns the BIP341 output key
    and its parity. It returns an error exactly if there is no output key.
  * It changes only its result area, its spill slots, the unused stack and
    free heap memory.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- What the caller knows after the call. -/
def Keyed (p : Permissions) (H : GoHeap) (S g link : Word) (key : Option (Bool × List UInt8))
    (cost : Nat) (s t : State) : Prop :=
  Runs link S g t ∧ TweakReply 0 key S t ∧ GoEffect p writerAssert H S [(S, 80)] cost s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link src ptr len cap : Word}
  {D depth e fee cost most top slots : Nat} {I : Word → Prop} {start first m : Memory}
  {s : State} {key left right : List UInt8}

/-- An input of the routine is a slice for a verified callee. -/
theorem inputSlice (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (data : Span (fun x => p.readable x ∧ I x) src key.length)
    (deep : e ≤ depth) (fits : slots ≤ top) (at_ : ptr = src)
    (size : len = word key.length)
    (room : key.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (bytes : ShaReply.argument start src (word key.length) = key) :
    SliceArg p H ⟨sp, e, slots⟩ m ptr len cap key := by
  subst at_ size
  refine ⟨rfl, room, (Source.input f (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)).enter f
    deep fits, ?_⟩
  refine (f.argument ?_).trans bytes
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := data.1; omega)]
  exact data.mono fun _ h => h.2

/-- An input of the routine is a slice for a library routine. -/
theorem calleeSlice {a b : Word} (run : Calls a b sp g s)
    (f : GoFrame p H ⟨sp, depth, top⟩ g I start s.mem)
    (data : Span (fun x => p.readable x ∧ I x) src key.length)
    (deep : 8 + e ≤ depth) (fits : slots ≤ 8 + top) (at_ : ptr = src)
    (size : len = word key.length)
    (room : key.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (bytes : ShaReply.argument start src (word key.length) = key) :
    SliceArg p H ⟨s.regs 4, e, slots⟩ s.mem ptr len cap key := by
  subst at_ size
  refine ⟨rfl, room, run.source f deep fits
    (.input f (data.mono fun _ h => h.1) (data.mono fun _ h => h.2)), ?_⟩
  refine (f.argument ?_).trans bytes
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := data.1; omega)]
  exact data.mono fun _ h => h.2

/-- The function returns the tweaked key. -/
theorem keyRun (tools : TreeTools p lib H I s.mem e fee most) (call : Calls outKey link S g s)
    (frame : GoFrame p H ⟨S, D, 80⟩ g I s.mem s.mem) (cached : writerAssert.Cached p H s.mem)
    (deep : 8 ≤ e ∧ e + 328 ≤ D)
    (key : SliceArg p H ⟨S, D, 80⟩ s.mem (s.regs 0) (s.regs 3) (s.regs 1) left)
    (root : SliceArg p H ⟨S, D, 80⟩ s.mem (s.regs 7) (s.regs 6) (s.regs 8) right)
    (sizes : left.length = 32 ∧ right.length = 32) (some_ : s.regs 0 ≠ 0) (short : 64 ≤ most)
    (room : keyCost H fee ≤ H.room s.mem) :
    Served p lib (Keyed p H S g link (Script.Taproot.tweakPubKey left right) (keyCost H fee) s)
      s := by
  -- The key and the root become inputs of the function.
  obtain ⟨os, list⟩ : ∃ os, os = [(s.regs 0, left.length), (s.regs 7, right.length)] := ⟨_, rfl⟩
  have wide : GoFrame p H ⟨S, D, 80⟩ g (Among I os) s.mem s.mem :=
    frame.sources fun r mem => by
      simp only [list, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact key.source
      exact root.source
  have tools : TreeTools p lib H (Among I os) s.mem e fee most := tools.widen frame
  have dataA := Among.span (I := I) (os := os) (r := (s.regs 0, left.length)) key.source.1
    (by rw [list]; exact .head _)
  have dataB := Among.span (I := I) (os := os) (r := (s.regs 7, right.length)) root.source.1
    (by rw [list]; exact .tail _ (.head _))
  generalize Among I os = J at *
  have bytesA : ShaReply.argument s.mem (s.regs 0) (word left.length) = left := by
    rw [← key.size]; exact key.bytes
  have bytesB : ShaReply.argument s.mem (s.regs 7) (word right.length) = right := by
    rw [← root.size]; exact root.bytes
  unfold keyCost at room ⊢
  have user := tools.base.user
  have code := tools.texts (outKey, btcdAMD64TaprootOutputKey) (by simp [treeTexts])
  have base : GoLocals writerAssert p H ⟨S, D, 80⟩ g J s.mem s.mem [(0, 80)] [] 0 s.mem :=
    ⟨wide, .refl, List.forall_mem_nil _, List.forall_mem_nil _, cached⟩
  have finish {t : State} {c : Nat} (le : c ≤ fee + pairCost H fee + fee)
      (run : Runs link (S - word 136 + word 136) g t)
      (reply : TweakReply 0 (Script.Taproot.tweakPubKey left right) (S - word 136 + word 136) t)
      (locals : GoLocals writerAssert p H ⟨S - word 136, D - 136, 216⟩ g J s.mem
        s.mem keyArea [] c t.mem) :
      Keyed p H S g link (Script.Taproot.tweakPubKey left right) (fee + pairCost H fee + fee) s
        t := by
    rw [BitVec.sub_add_cancel] at run reply
    refine ⟨run, reply, ?_⟩
    have done := closed (k := 136) (area := [(0, 80)]) (locals.weaken le) wide (by omega)
    simpa [GoLocals.parts, word] using done.effect
  -- The function parses the key.
  refine .block (keyEnter user code base (by omega) call)
    fun v ⟨hv, v0, v3, v1, _⟩ => ?_
  have grown := hv.locals.effect.grown
  refine (tools.keys.key J s.mem left v (hv.run.enter hv.locals.frame
    (tools.texts (_, btcdAMD64SchnorrParsePubKey) (by simp [treeTexts])) (by omega) (by decide))
    (calleeSlice hv.run hv.locals.frame dataA (by omega) (by decide) v0 (v3.trans key.size)
      (by rw [v1]; exact key.room) bytesA)
    (by omega) (fun _ => by rw [v0]; exact some_) (by have := grown.room; omega)).run
    fun w ⟨back, parsed, effect⟩ => ?_
  have hw := hv.reply (n := 24) (by omega) back effect (of_decide_eq_true rfl) (by decide)
    (by decide)
  by_cases bad : w.regs 3 = 0
  · -- The function hashes the key and the root.
    refine .block (keyHash user code hw (by omega) bad)
      fun t ⟨ht, t0, t3, t1, t7, t6, t8⟩ => ?_
    have grown := ht.locals.effect.grown
    have inner := ht.locals.frame
    refine (tweakRun (D := D - 136) (tools.now inner) ht.run
      (inner.enter (d := D - 136) (top := 80) (Nat.le_refl _) (by dsimp only; decide)).rebase
      ht.locals.cached (by omega)
      (inputSlice inner dataA (Nat.le_refl _) (by decide) t0 (t3.trans key.size)
        (by rw [t1]; exact key.room) bytesA)
      (inputSlice inner dataB (Nat.le_refl _) (by decide) t7 (t6.trans root.size)
        (by rw [t8]; exact root.room) bytesB)
      sizes short (by have := grown.room; omega)).bind fun u ⟨back, hash, effect⟩ => ?_
    have hu := ht.answer back effect (of_decide_eq_true rfl) (by decide) (by decide)
    -- The function moves the hash and calls the curve arithmetic.
    refine Served.block (keyCurve user code hu (by omega)) fun z ⟨hz, z0, z3, z1⟩ => ?_
    have moved : ShaReply.argument z.mem (S - word 136 + word 0) 32 =
        ShaReply.argument u.mem (S - word 136 + word 0) 32 :=
      argument_words (quad_words (o := 0) (w := words u.mem (S - word 136 + word 0))
        fun f mem => hz.locals.holds f (List.mem_append_left _ mem))
    rw [show S - word 136 + word 0 = S - word 136 from BitVec.add_zero _, hash] at moved
    have hz := hz.forget (l' := keyFields link s.regs) fun q mem => List.mem_append_right _ mem
    have grown := hz.locals.effect.grown
    refine (tools.calls.tweak J s.mem left (Script.Taproot.tapTweak left right) z
      (hz.run.enter hz.locals.frame (tools.texts (_, btcdAMD64TaprootOutputKeyFromTweak)
        (by simp [treeTexts])) (by omega) (by decide))
      (calleeSlice hz.run hz.locals.frame dataA (by omega) (by decide) z0 (z3.trans key.size)
        (by rw [z1]; exact key.room) bytesA)
      (by rw [hz.run.run.stack, BitVec.sub_add_cancel]; exact moved)
      (by omega) (fun _ => by rw [z0]; exact some_) (by have := grown.room; omega)).run
      fun t ⟨back, reply, effect⟩ => ?_
    have ht := hz.reply (n := 88) (by omega) back effect (of_decide_eq_true rfl)
      (by decide) (by decide)
    refine .block (keyLeave user code ht (by simp) call.canonical)
      fun u ⟨run, u0, u3, bytes, locals⟩ => .done (finish (by omega) run ?_ locals)
    rw [tweakPubKey_eq]
    refine ⟨fun none => by rw [u3]; exact reply.1 none, fun odd out some => ?_⟩
    obtain ⟨r3, r0, got⟩ := reply.2 odd out some
    refine ⟨u3.trans r3, by rw [u0]; exact r0, ?_⟩
    rw [show S - word 136 + word 136 + word 0 = S - word 136 + word 136 from BitVec.add_zero _]
    refine bytes.trans (Eq.trans ?_ got)
    rw [hz.run.run.stack]
    congr 1
    simp only [word]
    bv_decide
  · -- The key does not parse.
    refine .block (keyFail user code hw bad (by simp) call.canonical) fun u ⟨run, u3, um⟩ =>
      .done (finish (c := 0 + fee) (by omega) run ?_
        (by rw [um]; exact hw.locals.forget (List.forall_mem_nil _)))
    have none : Script.Taproot.tweakPubKey left right = none := by
      rw [tweakPubKey_eq]
      refine tweaked_none _ ?_
      have no : Schnorr.keyParses left ≠ true := fun yes => bad (parsed.mpr yes)
      simpa [Schnorr.keyParses, sizes.1, Secp256k1.parseXOnly] using no
    rw [none]
    exact ⟨fun _ => by rw [u3]; exact bad, fun _ _ no => by cases no⟩

end BtcLean.Impl.ISA.X86.Taproot
