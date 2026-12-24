import BtcLean.Impl.ISA.RV64.SegwitNested
import BtcLean.Impl.ISA.RV64.SegwitSaved

/-!
  # The hash of the selected output in the btcd BIP143 serializer on RV64

  The serializer asks for a hash object, builds the closure, calls
  DoubleHashRaw, copies the result to the object and appends it.

  Checked claims:
  * The appended bytes are the double hash of the output at the index of the
    signed input.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize BtcLean.Script.Sighash

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g tab d o z a q link : Word}
  {depth e fee cost size i : Nat} {I : Word → Prop} {start first m : Memory} {v : Args}
  {raw msg : List UInt8} {l : Fields} {s u : State} {post : State → Prop}

/-- The state after a step, at an offset from the entry of the serializer. -/
local notation "Stage'" => Stage p H sp g tab d depth I start first o z

/-- The fields that are known in this part of the run. -/
local notation "fields" => (120, 8, row start v i) :: base link tab d o z v

/-- The fields with the output mode and its odd successor. -/
local notation "modes" => (72, 4, mode v ||| 1) :: (76, 4, mode v) :: fields

/-- The hash of the output at the index of the signed input. -/
theorem Stage.single (h : Stage' (here + 962) modes cost size msg s)
    (env : Env p lib H depth I start e fee v raw i) (small : size + 32 < 2 ^ 61)
    (inside : i < TxRead.count start (v.tx + 32))
    (room : cost + (H.charge 32 + (H.charge 120 + fee + fee + fee)) ≤ H.room first)
    (next : ∀ t, Stage' (here + 1158) (base link tab d o z v)
      (cost + (H.charge 32 + (H.charge 120 + fee + fee + fee))) (size + 32)
      (msg ++ Sha256.sha256d (chosen start v i)) t → Served p lib post t) :
    Served p lib post s := by
  refine h.ask env .hash (askSingle (r := s.regs) h.seat env.code h.stack h.thread |> from_pc h.pc)
    (by decide) (by change cost + H.charge 32 ≤ _; omega) (of_decide_eq_true rfl)
    fun t q a0 own aside _ ht => ?_
  obtain ⟨m1, e1⟩ : ∃ m1, m1 = storeLE 8 t.mem (sp + 192) q := ⟨_, rfl⟩
  obtain ⟨m2, e2⟩ : ∃ m2, m2 = storeLE 8 m1 (sp + 152) btcdRV64WitnessSingleOutputFuncBase :=
    ⟨_, rfl⟩
  obtain ⟨m3, e3⟩ : ∃ m3, m3 = storeLE 8 m2 (sp + 160) v.tx := ⟨_, rfl⟩
  obtain ⟨m4, e4⟩ : ∃ m4, m4 = storeLE 8 m3 (sp + 168) v.index := ⟨_, rfl⟩
  have pos : t.regs 2 = sp ∧ t.regs 27 = g := ⟨ht.stack, ht.thread⟩
  have h1 := ht.put (t := ⟨here + 974, t.regs, m1⟩) (b := here + 974) 192 8 _ q e1
    (of_decide_eq_true rfl) (by decide) (by rw [e1]; exact Scan.read_eight _ _ _) ⟨rfl, pos⟩
  have h2 := h1.put (t := ⟨here + 974, t.regs, m2⟩) (b := here + 974) 152 8 _
    btcdRV64WitnessSingleOutputFuncBase e2
    (of_decide_eq_true rfl) (by decide) (by rw [e2]; exact Scan.read_eight _ _ _) ⟨rfl, pos⟩
  have h3 := h2.put (t := ⟨here + 974, t.regs, m3⟩) (b := here + 974) 160 8 _ v.tx e3
    (of_decide_eq_true rfl) (by decide) (by rw [e3]; exact Scan.read_eight _ _ _) ⟨rfl, pos⟩
  have h4 := h3.put (t := ⟨here + 974, t.regs, m4⟩) (b := here + 974) 168 8 _ v.index e4
    (of_decide_eq_true rfl) (by decide) (by rw [e4]; exact Scan.read_eight _ _ _) ⟨rfl, pos⟩
  have own4 := (((own.after (stored ht.seat (by decide) e1)).after
    (stored h1.seat (by decide) e2)).after
    (stored h2.seat (by decide) e3)).after (stored h3.seat (by decide) e4)
  have txAt : readLE t.mem (sp + 128) 8 = v.tx := ht.seat.holds (128, 8, v.tx) (by field_mem)
  have indexAt : readLE t.mem (sp + 96) 8 = v.index := ht.seat.holds (96, 8, v.index) (by field_mem)
  refine .block (sendClosure (r := t.regs) ht.seat env.code ht.stack ht.thread txAt indexAt
    |> from_pc ht.pc) fun u ⟨at_, u10⟩ => ?_
  rw [closed, a0, ← e1, ← e2, ← e3, ← e4] at at_
  refine h4.nested env at_ u10 (by field_mem) (by field_mem) (by field_mem) inside
    (env.short i inside) (by change cost + H.charge 32 + _ ≤ _; omega) (of_decide_eq_true rfl)
    fun w hw hash grown => ?_
  have own5 := own4.after grown
  refine .block (copySingle (r := w.regs) hw.seat env.code hw.stack hw.thread
    (hw.seat.holds (192, 8, q) (by field_mem)) own5.1 |> from_pc hw.pc)
    fun x ⟨xpc, x2, x27, copy⟩ => ?_
  have hx := hw.object own5 (.framed copy.1 (List.mem_singleton_self _)) aside ⟨xpc, x2, x27⟩
    (of_decide_eq_true rfl)
  have value : ShaReply.argument x.mem q 32 = Sha256.sha256d (chosen start v i) :=
    (HashDriver.copied copy).trans hash
  have len : (Sha256.sha256d (chosen start v i)).length = 32 := by
    rw [← value]
    exact List.length_ofFn
  have own6 : Own p H sp d depth I first q 32 x.mem := own5.after
    (own5.1.own (C := writerAssert) (rs := [(q, 32)]) (List.mem_singleton_self _)
      (.framed copy.1 (List.mem_singleton_self _))).grown
  have sends := sendSingle (r := x.regs) hx.seat env.code hx.stack hx.thread
    (hx.seat.holds (208, 8, tab) (by field_mem)) (hx.seat.holds (216, 8, d) (by field_mem))
    (hx.seat.holds (192, 8, q) (by field_mem)) |> from_pc hx.pc
  refine hx.emit env own6 (by rw [len]) (by rw [len]; exact value) (by rw [len]; exact sends)
    (by rw [len]) (by decide)
    (by rw [len]; exact small) (of_decide_eq_true rfl) fun y hy => ?_
  rw [len] at hy
  refine .block (joinOutputs (r := y.regs) hy.seat env.code hy.stack hy.thread |> from_pc hy.pc)
    fun k ⟨kpc, k2, k27, km⟩ => next k ?_
  refine ((hy.goto ⟨kpc, k2, k27⟩ km).forget fun q mem => ?_).weaken
    (by change cost + H.charge 32 + _ ≤ _; omega) le_rfl
  simp only [List.mem_cons]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr mem))))))

end BtcLean.Impl.ISA.RV64.Segwit
