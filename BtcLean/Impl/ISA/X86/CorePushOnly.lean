import BtcLean.Impl.ISA.Core.PushOnlyStep
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CorePushOnlyCode
import BtcLean.Impl.ISA.X86.CorePushOnlyEnv
import BtcLean.Impl.ISA.X86.LegacyHashRead

/-!
  # IsPushOnly on x86-64

  The function returns one if the script only pushes data, and zero
  otherwise. It writes only to the stack below its return address.

  Checked claims:
  * The loop decides the rest of the script from any token boundary.
  * A call returns the value of the reference function.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {m : Memory} {fs sp guard back obj data : Word} {r g : Nat → Word}
  {f : Flags} {code : List UInt8} {k : Nat} {u : State}

/-- What holds after the return. -/
structure PushDone (fs sp back : Word) (g : Nat → Word) (m : Memory) (code : List UInt8)
    (v : State) : Prop where
  /-- Control is back at the caller. -/
  site : CallSite (sp + 64#64) fs g back v
  /-- Only the stack has changed. -/
  same : Changes (spots sp pushSlots) m v.mem
  /-- The result. -/
  value : v.regs 0 = if Script.isPushOnly code then 1 else 0

/-- The function returns from its common exit. -/
private theorem finish (fixed : PushRoom p fs sp back obj data code.length)
    (env : PushEnv p fs guard obj data code u.mem) (pc : u.pc = pushFrom + 115)
    (tls : u.fsBase = fs) (top : u.regs 4 = sp) (df : u.directionFlag = false)
    (saved : Cells u.mem sp (pushSaved guard back g)) (rest : ∀ j ∈ [12, 13, 14, 15],
      u.regs j = g j) : ∃ v, CheckedTrace p u v ∧ CallSite (sp + 64#64) fs g back v ∧
      v.regs 0 = u.regs 0 ∧ v.mem = u.mem := by
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, v, path, pc, top, kept, tls, value, same⟩ := pushDone (f := f) env.linked fixed.room
    top fixed.tls env.canary fixed.user saved rest
  exact ⟨v, path, ⟨pc, top, kept, tls, path.direction.trans df⟩, value, same⟩

/-- The slots of the kept values. -/
private theorem saved_slots : cellSlots (pushSaved guard back g) =
    [((24#64 : Word), 8), (40#64, 8), (48#64, 8), (56#64, 8)] := rfl

/-- The call stores its return address below the frame. -/
private theorem linkStores {c : State} {link : Word}
    (call : Calling sp fs r m coreAMD64GetOpBase link c) :
    Changes (spots sp [(18446744073709551608#64, 8)]) m c.mem := by
  rw [call.mem, linkSlot_eq]
  exact storeLE_changes

/-- One call of the reader. -/
private theorem readOne (fixed : PushRoom p fs sp back obj data code.length) {c : State}
    (env : PushEnv p fs guard obj data code m) (inside : k ≤ code.length)
    (envC : PushEnv p fs guard obj data code c.mem) (df : c.directionFlag = false)
    (call : Calling sp fs r m coreAMD64GetOpBase (pushFrom + 71) c)
    (iter : c.regs 7 = sp + 8#64) (dst : c.regs 2 = sp + 20#64) (null : c.regs 1 = 0)
    (stop : c.regs 6 = data + word code.length)
    (cursor : readLE m (sp + 8#64) 8 = data + word k)
    (saved : Cells m sp (pushSaved guard back g)) :
    ∃ w, CheckedTrace p c w ∧ CallSite sp fs r (pushFrom + 71) w ∧
      Changes (spots sp pushSlots) m w.mem ∧ Cells w.mem sp (pushSaved guard back g) ∧
      Core.ReadResult (code.drop k) (data + word k) (readLE w.mem (sp + 8#64) 8)
        (readLE w.mem (sp + 20#64) 4) (w.regs 0) := by
  have small := env.script.small
  have linkOnly := linkStores call
  have cursorC : readLE c.mem (sp + 8#64) 8 = data + word k :=
    (linkOnly.read (Clear.apart (r := (sp + 8#64, 8)) fun q mem =>
      spots_apart (sp := sp) (os := [(18446744073709551608#64, 8)]) (zs := [(8#64, 8)])
        (by decide) q mem _ List.mem_cons_self)).trans cursor
  have savedC : Cells c.mem sp (pushSaved guard back g) :=
    saved.changes linkOnly (spots_apart (by rw [saved_slots]; decide))
  have count : (code.drop k).length = code.length - k := List.length_drop
  have endAt : data + word code.length = data + word k + word (code.drop k).length := by
    rw [count, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' inside]
  have part : Part (data + word k, (code.drop k).length) (data, code.length) := by
    refine Part.at_ (s := (data, code.length)) (word k) _ ?_
    rw [Counts.value (by omega), count]
    exact (Nat.add_sub_cancel' inside).le
  have piece : ShaReply.argument c.mem (data + word k) (word (code.drop k).length) =
      code.drop k := by
    have := slice_part envC.script.bytes (q := k) (n := code.length - k) (by omega) (by omega)
    rw [count, this]
    exact List.take_of_length_le (by rw [count])
  obtain ⟨w, path, site, same, result⟩ := readTokenAt (it := 8#64) (op := 20#64) (by decide)
    envC.reader call df (by decide) fixed.room fixed.tls fixed.away.reads iter dst null
    (stop.trans endAt) cursorC (fixed.bytes.mono_right part).reads
    (env.script.read.field k _ (by omega)) (by omega) piece
  dsimp only [readSlots] at same
  have wide : Changes (spots sp pushSlots) c.mem w.mem := same.parts fun q mem => by
    simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rcases mem with rfl | rfl | rfl <;> exact Part.offsets (by decide)
  refine ⟨w, path, site, Changes.trans (linkOnly.parts ?_) wide,
    savedC.changes same (spots_apart (by rw [saved_slots]; decide)), result⟩
  intro q mem
  obtain rfl : q = (sp + 18446744073709551608#64, 8) := List.mem_singleton.mp mem
  exact ⟨_, List.mem_singleton_self _, Part.offsets (by decide)⟩

/-- The two results of the reader and what they say about the script. -/
private theorem result_cases {bytes : List UInt8} {ptr cursor opcode value : Word}
    (result : Core.ReadResult bytes ptr cursor opcode value) (some : bytes ≠ []) :
    ∃ op : Nat, op < 256 ∧ (value = 0 ∨ value = 1) ∧ opcode = word op ∧
      if value = 1 ∧ op ≤ 0x60 then ∃ j, 0 < j ∧ j ≤ bytes.length ∧
        cursor = ptr + word j ∧ Script.isPushOnly bytes = Script.isPushOnly (bytes.drop j)
      else Script.isPushOnly bytes = false := by
  unfold Core.ReadResult at result
  split at result
  · rename_i read
    obtain ⟨rfl, rfl, -⟩ := result
    exact ⟨255, by decide, .inl rfl, rfl, by
      rw [ite_eq_right (by decide)]
      exact Core.pushOnly_none read some⟩
  · rename_i tok rest read
    obtain ⟨rfl, rfl, rfl⟩ := result
    obtain ⟨tail, pos, fit, -⟩ := Core.separators_some read
    refine ⟨tok.opcode.toNat, tok.opcode.toNat_lt, .inr rfl, rfl, ?_⟩
    rw [Core.pushOnly_some read, tail]
    by_cases small : tok.opcode.toNat ≤ 0x60
    · rw [ite_eq_left ⟨rfl, small⟩]
      exact ⟨tok.byteSize, pos, fit, rfl, by simp [small]⟩
    · rw [ite_eq_right fun h => small h.2]
      simp [small]

/-- The loop decides the rest of the script. -/
theorem pushLoop (fixed : PushRoom p fs sp back obj data code.length) (d : Nat) :
    ∀ (k : Nat) (u : State), code.length - k = d → k ≤ code.length →
      PushEnv p fs guard obj data code u.mem → u.pc = pushFrom + 82 →
      u.fsBase = fs → u.regs 4 = sp → u.regs 5 = obj → u.regs 3 = sp + 20#64 →
      (∀ j ∈ [12, 13, 14, 15], u.regs j = g j) → u.directionFlag = false →
      readLE u.mem (sp + 8#64) 8 = data + word k →
      Cells u.mem sp (pushSaved guard back g) →
      ∃ v, CheckedTrace p u v ∧ PushDone fs sp back g u.mem (code.drop k) v := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k u size inside env pc tls top r5 r3 rest df cursor saved
    have small := env.script.small
    have fits : data.toNat + code.length < 2 ^ 64 := by
      by_cases none : code.length = 0
      · have := data.isLt
        omega
      · have low := (env.script.read.2 0 (by omega)).1
        have high := (env.script.read.2 (code.length - 1) (by omega)).1
        simp only [BitVec.add_zero] at low
        omega
    obtain ⟨pcU, r, f, m, fsU⟩ := u
    dsimp only at *
    subst pc tls
    obtain ⟨-, c, path, stage⟩ := pushHead (f := f) (fs := fsU) env.linked fixed.room top r5 r3
      env.script.object env.script.objectRead small inside fits cursor
    by_cases last : k = code.length
    · rw [ite_eq_left last] at stage
      obtain ⟨pcC, tlsC, topC, one, keptC, memC⟩ := stage
      obtain ⟨v, back_, site, value, same⟩ := finish (u := c) fixed (memC ▸ env) pcC tlsC topC
        (path.direction.trans df) (memC ▸ saved) fun j mem => (keptC j mem).trans (rest j mem)
      refine ⟨v, path.trans back_, site, by rw [same, memC]; exact .refl, ?_⟩
      rw [value, one, last, List.drop_length]
      simp [Script.isPushOnly]
    · rw [ite_eq_right last] at stage
      obtain ⟨call, iter, dst, null, stop⟩ := stage
      have wideLink : Changes (spots sp pushSlots) m c.mem := (linkStores call).parts fun q mem =>
        by
        obtain rfl : q = (sp + 18446744073709551608#64, 8) := List.mem_singleton.mp mem
        exact ⟨_, List.mem_singleton_self _, Part.offsets (by decide)⟩
      have envC := env.keep fixed path wideLink
      obtain ⟨w, path2, ⟨pcW, topW, keptW, tlsW, dfW⟩, same, savedW, result⟩ := readOne fixed env
        inside envC (path.direction.trans df) call iter dst null stop cursor saved
      have envW := env.keep (t := w) fixed (path.trans path2) same
      rw [calleeSaved_all] at keptW
      obtain ⟨w3, w5, w12, w13, w14, w15⟩ := keptW
      have restW : ∀ j ∈ [12, 13, 14, 15], w.regs j = g j := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
          and_true] at rest ⊢
        exact ⟨w12.trans rest.1, w13.trans rest.2.1, w14.trans rest.2.2.1, w15.trans rest.2.2.2⟩
      have some : code.drop k ≠ [] := by
        intro none
        have := congrArg List.length none
        rw [List.length_drop, List.length_nil] at this
        omega
      obtain ⟨op, byte, got, opcode, verdict⟩ := result_cases result some
      obtain ⟨pcX, rW, fW, mW, fsW⟩ := w
      dsimp only at *
      subst pcW tlsW
      obtain ⟨-, x, path3, tlsX, topX, memX, keptX, stage⟩ := pushRead (f := fW) (fs := fsW)
        envW.linked fixed.room topW byte got opcode
      have restX (j) (mem : j ∈ [12, 13, 14, 15]) : x.regs j = g j :=
        (keptX j (by simp only [calleeSaved, List.mem_cons] at mem ⊢; tauto)).trans (restW j mem)
      have dfX := path3.direction.trans dfW
      have before := (path.trans path2).trans path3
      rw [← memX] at envW savedW same
      by_cases go : rW 0 = 1 ∧ op ≤ 0x60
      · rw [ite_eq_left go] at stage verdict
        obtain ⟨j, pos, le, moved, same2⟩ := verdict
        obtain ⟨v, back_, done⟩ := ih (code.length - (k + j)) (by omega) (k + j) x rfl
          (by rw [List.length_drop] at le; omega) envW stage tlsX topX
          ((keptX 5 (by decide)).trans (w5.trans r5)) ((keptX 3 (by decide)).trans (w3.trans r3))
          restX dfX (by rw [memX, moved, BitVec.add_assoc, Counts.add]) savedW
        refine ⟨v, before.trans back_, done.site, same.trans done.same, ?_⟩
        rw [done.value, ← List.drop_drop, same2]
      · rw [ite_eq_right go] at stage verdict
        obtain ⟨v, back_, site, value, same3⟩ := finish (u := x) fixed envW stage.1 tlsX topX dfX
          savedW restX
        refine ⟨v, before.trans back_, site, by rw [same3]; exact same, ?_⟩
        rw [value, stage.2, verdict]
        rfl

/-- A call of IsPushOnly returns the value of the reference function. -/
theorem pushOnly {c : State} (call : Calling (sp + 64#64) fs g m pushEntry back c)
    (df : c.directionFlag = false) (fixed : PushRoom p fs sp back obj data code.length)
    (arg : c.regs 7 = obj) (env : PushEnv p fs guard obj data code c.mem) :
    ∃ v, CheckedTrace p c v ∧ PushDone fs sp back g c.mem code v := by
  have link := call.link
  obtain ⟨pc, r, f, m1, fs1⟩ := c
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  have top : r 4 = sp + 56#64 := by
    refine top.trans ?_
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  dsimp only at link kept fixed env arg ⊢
  rw [top] at link
  have small := env.script.small
  obtain ⟨-, u, path, pcU, tlsU, topU, objU, dataU, keptU, same⟩ := pushFront (f := f) env.linked
    fixed.room top arg fixed.tls fixed.away.reads env.canary env.script.object
    env.script.objectRead small fixed.object.reads
  have wide : Changes (spots sp pushSlots) m1 u.mem := same.parts fun q mem => by
    obtain rfl : q = (sp + 40#64, 8) := List.mem_singleton.mp mem
    exact ⟨_, List.mem_singleton_self _, Part.offsets (by decide)⟩
  have envU := env.keep (t := u) fixed path wide
  have linkU : readLE u.mem (sp + 56#64) 8 = back := by
    have cells : Cells m1 sp [(56#64, 8, back)] := by simpa [Cells] using link
    exact cells.changes same (spots_apart (show ∀ o ∈ [((40#64 : Word), 8)], ∀ z ∈
      [((56#64 : Word), 8)], SlotsApart o z by decide)) _ List.mem_cons_self
  have dfU := path.direction.trans df
  obtain ⟨pcV, rU, fU, mU, fsU⟩ := u
  dsimp only at pcU tlsU topU objU dataU keptU envU linkU dfU wide path
  subst pcU tlsU
  obtain ⟨-, w, path2, pcW, tlsW, topW, r5, r3, rest, same2, cursor, saved⟩ := pushEnter (f := fU)
    envU.linked fixed.room topU objU dataU fixed.tls fixed.away.reads envU.canary linkU
  have wide2 : Changes (spots sp pushSlots) mU w.mem := same2.parts fun q mem => by
    obtain rfl : q = (sp + 8#64, 48) := List.mem_singleton.mp mem
    exact ⟨_, List.mem_singleton_self _, Part.offsets (by decide)⟩
  have envW := envU.keep (t := w) fixed path2 wide2
  rw [calleeSaved_all] at keptU kept
  obtain ⟨u3, u5, u12, u13, u14, u15⟩ := keptU
  obtain ⟨g3, g5, g12, g13, g14, g15⟩ := kept
  have savedW : Cells w.mem sp (pushSaved guard back g) := by
    rwa [pushSaved, u3, u5, g3, g5] at saved
  obtain ⟨v, path3, done⟩ := pushLoop fixed _ 0 w rfl (Nat.zero_le _) envW pcW tlsW topW r5 r3
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true] at rest ⊢
      exact ⟨rest.1.trans (u12.trans g12), rest.2.1.trans (u13.trans g13),
        rest.2.2.1.trans (u14.trans g14), rest.2.2.2.trans (u15.trans g15)⟩)
    (path2.direction.trans dfU) (cursor.trans (BitVec.add_zero data).symm) savedW
  exact ⟨v, (path.trans path2).trans path3, done.site, (wide.trans wide2).trans done.same,
    done.value⟩

end BtcLean.Impl.ISA.X86.ScriptHash
