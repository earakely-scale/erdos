import FormalConjectures.ErdosProblems.«414»

/-!
# Erdős Problem 414 for `m, n ≤ 10000`

Erdős Problem 414: with `h(n) = n + τ(n)` (`Erdos414.h`, `τ` the number of divisors), is it
true that for all `m, n > 0` some iterates meet, `h^[i] m = h^[j] n`? This file proves it for
`m, n ≤ 10000` (`erdos_414_le_10000`), stated as the Formal Conjectures `erdos_414` with the extra
hypotheses `m ≤ 10000` and `n ≤ 10000`. The general statement is open.

Every `n ∈ [1, 10000]` reaches `11118` (a value on the orbit of `1`) under iteration of `h`
(`reaches_le`), so any two such orbits meet at `11118`.

Method:
* `h_eq`: `h n = hfast n`, where `hfast` counts divisors by trial division up to `√n`
  (`tauLoop`; divisors `d` with `d * d < n` count twice, via the pairing `d ↦ n / d`).
* `sw` sweeps `v` downward through a chunk `[lo, hi)`, keeping an ascending list of values known
  to reach `11118`: `v` reaches it if `hfast v` is in the list. Every `v ≤ 10000` must reach it.
  The list starts as the window `W(j-1)` of such values just above the chunk, and at the end
  it must contain the window `W(j)` just above the next chunk (`sw_sound`).
* Each `chunkj` runs one `sw` with `decide +kernel`; `reaches_le` chains them from `W0 = [11118]`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos414Small

open Erdos414 Finset

/-- `tauLoop n f d`: divisors `e ≥ d` of `n` with `e * e ≤ n`, those with `e * e < n` counted
twice (trial division, at most `f` steps). -/
def tauLoop (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, d =>
    if n < d * d then 0
    else (if n % d = 0 then (if d * d = n then 1 else 2) else 0) + tauLoop n f (d + 1)

theorem tauLoop_eq (n : ℕ) : ∀ (f d : ℕ), 1 ≤ d → n < (d + f) * (d + f) →
    tauLoop n f d = 2 * #{e ∈ Icc d n | e ∣ n ∧ e * e < n} + #{e ∈ Icc d n | e ∣ n ∧ e * e = n} := by
  intro f
  induction f with
  | zero =>
    intro d hd hf
    have h1 : #{e ∈ Icc d n | e ∣ n ∧ e * e < n} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he ⟨_, h⟩
      have := (mem_Icc.1 he).1
      have := Nat.mul_le_mul this this
      simp at hf; omega
    have h2 : #{e ∈ Icc d n | e ∣ n ∧ e * e = n} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e he ⟨_, h⟩
      have := (mem_Icc.1 he).1
      have := Nat.mul_le_mul this this
      simp at hf; omega
    simp [tauLoop, h1, h2]
  | succ f ih =>
    intro d hd hf
    by_cases hlt : n < d * d
    · have h1 : #{e ∈ Icc d n | e ∣ n ∧ e * e < n} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he ⟨_, h⟩
        have := (mem_Icc.1 he).1
        have := Nat.mul_le_mul this this
        omega
      have h2 : #{e ∈ Icc d n | e ∣ n ∧ e * e = n} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he ⟨_, h⟩
        have := (mem_Icc.1 he).1
        have := Nat.mul_le_mul this this
        omega
      simp [tauLoop, hlt, h1, h2]
    · have hdn : d ≤ n := le_trans (Nat.le_mul_of_pos_left d hd) (not_lt.1 hlt)
      have hrec := ih (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hf)
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hdn, filter_insert, filter_insert]
      have hnm : d ∉ Icc (d + 1) n := by simp
      simp only [tauLoop, hlt, if_false, hrec]
      by_cases hdv : d ∣ n
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hdv
        by_cases heq : d * d = n
        · have hlt' : ¬ d * d < n := by omega
          rw [if_pos hmod, if_pos heq, if_neg (by tauto), if_pos ⟨hdv, heq⟩,
            card_insert_of_notMem (by simp)]
          omega
        · have hlt' : d * d < n := by omega
          rw [if_pos hmod, if_neg heq, if_pos ⟨hdv, hlt'⟩, if_neg (by tauto),
            card_insert_of_notMem (by simp)]
          omega
      · have hmod : n % d ≠ 0 := fun h => hdv (Nat.dvd_of_mod_eq_zero h)
        rw [if_neg hmod, if_neg (by tauto), if_neg (by tauto)]
        omega

theorem filter_Icc_eq (n : ℕ) (hn : 0 < n) (p : ℕ → Prop) [DecidablePred p] :
    ({e ∈ Icc 1 n | e ∣ n ∧ p e} : Finset ℕ) = {e ∈ n.divisors | p e} := by
  ext e
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨-, hd, hp⟩
    exact ⟨⟨hd, hn.ne'⟩, hp⟩
  · rintro ⟨⟨hd, -⟩, hp⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd, hp⟩

theorem card_divisors_eq (n : ℕ) (hn : 0 < n) :
    n.divisors.card = 2 * #{e ∈ Icc 1 n | e ∣ n ∧ e * e < n} + #{e ∈ Icc 1 n | e ∣ n ∧ e * e = n} := by
  rw [filter_Icc_eq n hn (fun e => e * e < n), filter_Icc_eq n hn (fun e => e * e = n)]
  have hbij : #{e ∈ n.divisors | n < e * e} = #{e ∈ n.divisors | e * e < n} := by
    apply Finset.card_bij' (fun e _ => n / e) (fun e _ => n / e)
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he ⊢
      obtain ⟨⟨hd, -⟩, hlt⟩ := he
      refine ⟨⟨Nat.div_dvd_of_dvd hd, hn.ne'⟩, ?_⟩
      obtain ⟨q, rfl⟩ := hd
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [Nat.mul_div_cancel_left q he0]
      nlinarith
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he ⊢
      obtain ⟨⟨hd, -⟩, hlt⟩ := he
      refine ⟨⟨Nat.div_dvd_of_dvd hd, hn.ne'⟩, ?_⟩
      obtain ⟨q, rfl⟩ := hd
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [Nat.mul_div_cancel_left q he0]
      nlinarith
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he
      exact Nat.div_div_self he.1.1 hn.ne'
    · intro e he
      simp only [mem_filter, Nat.mem_divisors] at he
      exact Nat.div_div_self he.1.1 hn.ne'
  have h1 := Finset.card_filter_add_card_filter_not (s := n.divisors) (fun e => e * e < n)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := {e ∈ n.divisors | ¬ e * e < n}) (fun e => e * e = n)
  rw [filter_filter, filter_filter] at h2
  have e1 : ({e ∈ n.divisors | ¬ e * e < n ∧ e * e = n} : Finset ℕ) = {e ∈ n.divisors | e * e = n} :=
    filter_congr fun e _ => by omega
  have e2 : ({e ∈ n.divisors | ¬ e * e < n ∧ ¬ e * e = n} : Finset ℕ) =
      {e ∈ n.divisors | n < e * e} :=
    filter_congr fun e _ => by omega
  rw [e1, e2, hbij] at h2
  omega

/-- `h` computed by trial division up to `√n`. -/
def hfast (n : ℕ) : ℕ := n + tauLoop n (n + 1) 1

theorem h_eq (n : ℕ) : h n = hfast n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h, hfast, tauLoop]
  · unfold h hfast
    rw [card_divisors_eq n hn, tauLoop_eq n (n + 1) 1 le_rfl (by nlinarith)]

/-- `memS x G`: `x` occurs in the ascending list `G` (scanning stops at the first entry `≥ x`). -/
def memS (x : ℕ) : List ℕ → Bool
  | [] => false
  | g :: G => if g < x then memS x G else g == x

theorem mem_of_memS (x : ℕ) : ∀ G : List ℕ, memS x G = true → x ∈ G
  | [] => by simp [memS]
  | g :: G => by
    unfold memS
    split_ifs with hg
    · intro hm
      exact List.mem_cons_of_mem g (mem_of_memS x G hm)
    · intro hm
      simp only [beq_iff_eq] at hm
      simp [hm]

/-- `n` reaches `11118` under iteration of `h`. -/
def Reaches (n : ℕ) : Prop := ∃ i, h^[i] n = 11118

/-- Sweep `v = lo + c - 1, …, lo`, keeping in `G` (ascending) values that reach `11118`: `v` is
added if `hfast v ∈ G`. Every `v ≤ N` must be added, and at the end `W ⊆ G`. -/
def sw (N lo : ℕ) (W : List ℕ) : ℕ → List ℕ → Bool
  | 0, G => W.all fun w => memS w G
  | c + 1, G =>
    if memS (hfast (lo + c)) G then sw N lo W c ((lo + c) :: G)
    else if lo + c ≤ N then false else sw N lo W c G

theorem sw_sound (N lo : ℕ) (W : List ℕ) : ∀ (c : ℕ) (G : List ℕ), (∀ g ∈ G, Reaches g) →
    sw N lo W c G = true →
      (∀ w ∈ W, Reaches w) ∧ ∀ n, lo ≤ n → n < lo + c → n ≤ N → Reaches n := by
  intro c
  induction c with
  | zero =>
    intro G hG hs
    simp only [sw, List.all_eq_true] at hs
    exact ⟨fun w hw => hG w (mem_of_memS w G (hs w hw)), fun n h1 h2 _ => by omega⟩
  | succ c ih =>
    intro G hG hs
    unfold sw at hs
    split_ifs at hs with hm hN
    · have hv : Reaches (lo + c) := by
        obtain ⟨i, hi⟩ := hG _ (mem_of_memS _ _ hm)
        exact ⟨i + 1, by rw [Function.iterate_succ_apply, h_eq]; exact hi⟩
      have hG' : ∀ g ∈ (lo + c) :: G, Reaches g := by
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · exact hv
        · exact hG g hg
      obtain ⟨hW, hn⟩ := ih _ hG' hs
      refine ⟨hW, fun n h1 h2 h3 => ?_⟩
      rcases Nat.lt_or_ge n (lo + c) with hlt | hge
      · exact hn n h1 hlt h3
      · exact (show n = lo + c by omega) ▸ hv
    · obtain ⟨hW, hn⟩ := ih G hG hs
      exact ⟨hW, fun n h1 h2 h3 => hn n h1 (by omega) h3⟩

/-- `W0 = [T]`. -/
def W0 : List ℕ := [11118]

/-- Good values (reaching `11118`) in `[10118, 10198)`. -/
def W1 : List ℕ := [10118, 10119, 10120, 10121, 10122, 10123, 10124, 10125, 10126, 10127, 10128, 10129, 10130, 10131, 10132, 10133, 10134, 10135, 10136, 10137, 10138, 10139, 10140, 10141, 10142, 10143, 10144, 10145, 10146, 10147, 10148, 10149, 10150, 10151, 10152, 10153, 10154, 10155, 10156, 10157, 10158, 10159, 10160, 10161, 10162, 10163, 10164, 10165, 10166, 10167, 10168, 10169, 10170, 10171, 10172, 10173, 10174, 10175, 10176, 10177, 10178, 10179, 10180, 10181, 10182, 10183, 10184, 10185, 10186, 10187, 10188, 10189, 10190, 10191, 10192, 10193, 10194, 10195, 10196, 10197]

/-- Good values (reaching `11118`) in `[9118, 9198)`. -/
def W2 : List ℕ := [9118, 9119, 9120, 9121, 9122, 9123, 9124, 9125, 9126, 9127, 9128, 9129, 9130, 9131, 9132, 9133, 9134, 9135, 9136, 9137, 9138, 9139, 9140, 9141, 9142, 9143, 9144, 9145, 9146, 9147, 9148, 9149, 9150, 9151, 9152, 9153, 9154, 9155, 9156, 9157, 9158, 9159, 9160, 9161, 9162, 9163, 9164, 9165, 9166, 9167, 9168, 9169, 9170, 9171, 9172, 9173, 9174, 9175, 9176, 9177, 9178, 9179, 9180, 9181, 9182, 9183, 9184, 9185, 9186, 9187, 9188, 9189, 9190, 9191, 9192, 9193, 9194, 9195, 9196, 9197]

/-- Good values (reaching `11118`) in `[8118, 8198)`. -/
def W3 : List ℕ := [8118, 8119, 8120, 8121, 8122, 8123, 8124, 8125, 8126, 8127, 8128, 8129, 8130, 8131, 8132, 8133, 8134, 8135, 8136, 8137, 8138, 8139, 8140, 8141, 8142, 8143, 8144, 8145, 8146, 8147, 8148, 8149, 8150, 8151, 8152, 8153, 8154, 8155, 8156, 8157, 8158, 8159, 8160, 8161, 8162, 8163, 8164, 8165, 8166, 8167, 8168, 8169, 8170, 8171, 8172, 8173, 8174, 8175, 8176, 8177, 8178, 8179, 8180, 8181, 8182, 8183, 8184, 8185, 8186, 8187, 8188, 8189, 8190, 8191, 8192, 8193, 8194, 8195, 8196, 8197]

/-- Good values (reaching `11118`) in `[7118, 7198)`. -/
def W4 : List ℕ := [7118, 7119, 7120, 7121, 7122, 7123, 7124, 7125, 7126, 7127, 7128, 7129, 7130, 7131, 7132, 7133, 7134, 7135, 7136, 7137, 7138, 7139, 7140, 7141, 7142, 7143, 7144, 7145, 7146, 7147, 7148, 7149, 7150, 7151, 7152, 7153, 7154, 7155, 7156, 7157, 7158, 7159, 7160, 7161, 7162, 7163, 7164, 7165, 7166, 7167, 7168, 7169, 7170, 7171, 7172, 7173, 7174, 7175, 7176, 7177, 7178, 7179, 7180, 7181, 7182, 7183, 7184, 7185, 7186, 7187, 7188, 7189, 7190, 7191, 7192, 7193, 7194, 7195, 7196, 7197]

/-- Good values (reaching `11118`) in `[6118, 6198)`. -/
def W5 : List ℕ := [6118, 6119, 6120, 6121, 6122, 6123, 6124, 6125, 6126, 6127, 6128, 6129, 6130, 6131, 6132, 6133, 6134, 6135, 6136, 6137, 6138, 6139, 6140, 6141, 6142, 6143, 6144, 6145, 6146, 6147, 6148, 6149, 6150, 6151, 6152, 6153, 6154, 6155, 6156, 6157, 6158, 6159, 6160, 6161, 6162, 6163, 6164, 6165, 6166, 6167, 6168, 6169, 6170, 6171, 6172, 6173, 6174, 6175, 6176, 6177, 6178, 6179, 6180, 6181, 6182, 6183, 6184, 6185, 6186, 6187, 6188, 6189, 6190, 6191, 6192, 6193, 6194, 6195, 6196, 6197]

/-- Good values (reaching `11118`) in `[5118, 5198)`. -/
def W6 : List ℕ := [5118, 5119, 5120, 5121, 5122, 5123, 5124, 5125, 5126, 5127, 5128, 5129, 5130, 5131, 5132, 5133, 5134, 5135, 5136, 5137, 5138, 5139, 5140, 5141, 5142, 5143, 5144, 5145, 5146, 5147, 5148, 5149, 5150, 5151, 5152, 5153, 5154, 5155, 5156, 5157, 5158, 5159, 5160, 5161, 5162, 5163, 5164, 5165, 5166, 5167, 5168, 5169, 5170, 5171, 5172, 5173, 5174, 5175, 5176, 5177, 5178, 5179, 5180, 5181, 5182, 5183, 5184, 5185, 5186, 5187, 5188, 5189, 5190, 5191, 5192, 5193, 5194, 5195, 5196, 5197]

/-- Good values (reaching `11118`) in `[4118, 4198)`. -/
def W7 : List ℕ := [4118, 4119, 4120, 4121, 4122, 4123, 4124, 4125, 4126, 4127, 4128, 4129, 4130, 4131, 4132, 4133, 4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141, 4142, 4143, 4144, 4145, 4146, 4147, 4148, 4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156, 4157, 4158, 4159, 4160, 4161, 4162, 4163, 4164, 4165, 4166, 4167, 4168, 4169, 4170, 4171, 4172, 4173, 4174, 4175, 4176, 4177, 4178, 4179, 4180, 4181, 4182, 4183, 4184, 4185, 4186, 4187, 4188, 4189, 4190, 4191, 4192, 4193, 4194, 4195, 4196, 4197]

/-- Good values (reaching `11118`) in `[3118, 3198)`. -/
def W8 : List ℕ := [3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3130, 3131, 3132, 3133, 3134, 3135, 3136, 3137, 3138, 3139, 3140, 3141, 3142, 3143, 3144, 3145, 3146, 3147, 3148, 3149, 3150, 3151, 3152, 3153, 3154, 3155, 3156, 3157, 3158, 3159, 3160, 3161, 3162, 3163, 3164, 3165, 3166, 3167, 3168, 3169, 3170, 3171, 3172, 3173, 3174, 3175, 3176, 3177, 3178, 3179, 3180, 3181, 3182, 3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194, 3195, 3196, 3197]

/-- Good values (reaching `11118`) in `[2118, 2198)`. -/
def W9 : List ℕ := [2118, 2119, 2120, 2121, 2122, 2123, 2124, 2125, 2126, 2127, 2128, 2129, 2130, 2131, 2132, 2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145, 2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197]

/-- Good values (reaching `11118`) in `[1118, 1198)`. -/
def W10 : List ℕ := [1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1151, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172, 1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197]

/-- Good values (reaching `11118`) in `[118, 198)`. -/
def W11 : List ℕ := [118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197]

/-- Good values (reaching `11118`) in `[1, 81)`. -/
def W12 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]

theorem chunk1 (hW : ∀ g ∈ W0, Reaches g) :
    (∀ g ∈ W1, Reaches g) ∧ ∀ n, 10118 ≤ n → n < 11118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 10118 W1 1000 W0 hW (by decide +kernel)

theorem chunk2 (hW : ∀ g ∈ W1, Reaches g) :
    (∀ g ∈ W2, Reaches g) ∧ ∀ n, 9118 ≤ n → n < 10118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 9118 W2 1000 W1 hW (by decide +kernel)

theorem chunk3 (hW : ∀ g ∈ W2, Reaches g) :
    (∀ g ∈ W3, Reaches g) ∧ ∀ n, 8118 ≤ n → n < 9118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 8118 W3 1000 W2 hW (by decide +kernel)

theorem chunk4 (hW : ∀ g ∈ W3, Reaches g) :
    (∀ g ∈ W4, Reaches g) ∧ ∀ n, 7118 ≤ n → n < 8118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 7118 W4 1000 W3 hW (by decide +kernel)

theorem chunk5 (hW : ∀ g ∈ W4, Reaches g) :
    (∀ g ∈ W5, Reaches g) ∧ ∀ n, 6118 ≤ n → n < 7118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 6118 W5 1000 W4 hW (by decide +kernel)

theorem chunk6 (hW : ∀ g ∈ W5, Reaches g) :
    (∀ g ∈ W6, Reaches g) ∧ ∀ n, 5118 ≤ n → n < 6118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 5118 W6 1000 W5 hW (by decide +kernel)

theorem chunk7 (hW : ∀ g ∈ W6, Reaches g) :
    (∀ g ∈ W7, Reaches g) ∧ ∀ n, 4118 ≤ n → n < 5118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 4118 W7 1000 W6 hW (by decide +kernel)

theorem chunk8 (hW : ∀ g ∈ W7, Reaches g) :
    (∀ g ∈ W8, Reaches g) ∧ ∀ n, 3118 ≤ n → n < 4118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 3118 W8 1000 W7 hW (by decide +kernel)

theorem chunk9 (hW : ∀ g ∈ W8, Reaches g) :
    (∀ g ∈ W9, Reaches g) ∧ ∀ n, 2118 ≤ n → n < 3118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 2118 W9 1000 W8 hW (by decide +kernel)

theorem chunk10 (hW : ∀ g ∈ W9, Reaches g) :
    (∀ g ∈ W10, Reaches g) ∧ ∀ n, 1118 ≤ n → n < 2118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 1118 W10 1000 W9 hW (by decide +kernel)

theorem chunk11 (hW : ∀ g ∈ W10, Reaches g) :
    (∀ g ∈ W11, Reaches g) ∧ ∀ n, 118 ≤ n → n < 1118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 118 W11 1000 W10 hW (by decide +kernel)

theorem chunk12 (hW : ∀ g ∈ W11, Reaches g) :
    (∀ g ∈ W12, Reaches g) ∧ ∀ n, 1 ≤ n → n < 118 → n ≤ 10000 → Reaches n :=
  sw_sound 10000 1 W12 117 W11 hW (by decide +kernel)

/-- Every `n ∈ [1, 10000]` reaches `11118` under iteration of `h`. -/
theorem reaches_le (n : ℕ) (h1 : 1 ≤ n) (hN : n ≤ 10000) : Reaches n := by
  have w0 : ∀ g ∈ W0, Reaches g := by
    intro g hg
    simp only [W0, List.mem_singleton] at hg
    exact ⟨0, hg ▸ rfl⟩
  obtain ⟨w1, r1⟩ := chunk1 w0
  obtain ⟨w2, r2⟩ := chunk2 w1
  obtain ⟨w3, r3⟩ := chunk3 w2
  obtain ⟨w4, r4⟩ := chunk4 w3
  obtain ⟨w5, r5⟩ := chunk5 w4
  obtain ⟨w6, r6⟩ := chunk6 w5
  obtain ⟨w7, r7⟩ := chunk7 w6
  obtain ⟨w8, r8⟩ := chunk8 w7
  obtain ⟨w9, r9⟩ := chunk9 w8
  obtain ⟨w10, r10⟩ := chunk10 w9
  obtain ⟨w11, r11⟩ := chunk11 w10
  obtain ⟨w12, r12⟩ := chunk12 w11
  rcases Nat.lt_or_ge n 10118 with h1 | h1
  swap; · exact r1 n h1 (by omega) hN
  rcases Nat.lt_or_ge n 9118 with h2 | h2
  swap; · exact r2 n h2 (by omega) hN
  rcases Nat.lt_or_ge n 8118 with h3 | h3
  swap; · exact r3 n h3 (by omega) hN
  rcases Nat.lt_or_ge n 7118 with h4 | h4
  swap; · exact r4 n h4 (by omega) hN
  rcases Nat.lt_or_ge n 6118 with h5 | h5
  swap; · exact r5 n h5 (by omega) hN
  rcases Nat.lt_or_ge n 5118 with h6 | h6
  swap; · exact r6 n h6 (by omega) hN
  rcases Nat.lt_or_ge n 4118 with h7 | h7
  swap; · exact r7 n h7 (by omega) hN
  rcases Nat.lt_or_ge n 3118 with h8 | h8
  swap; · exact r8 n h8 (by omega) hN
  rcases Nat.lt_or_ge n 2118 with h9 | h9
  swap; · exact r9 n h9 (by omega) hN
  rcases Nat.lt_or_ge n 1118 with h10 | h10
  swap; · exact r10 n h10 (by omega) hN
  rcases Nat.lt_or_ge n 118 with h11 | h11
  swap; · exact r11 n h11 (by omega) hN
  exact r12 n (by omega) (by omega) hN

/-- FC's `erdos_414` for `m, n ≤ 10000`: the `h`-orbits of any two such numbers meet. -/
theorem erdos_414_le_10000 : ∀ᵉ (m > 0) (n > 0), m ≤ 10000 → n ≤ 10000 → ∃ i j, h^[i] m = h^[j] n := by
  intro m hm n hn hmN hnN
  obtain ⟨i, hi⟩ := reaches_le m hm hmN
  obtain ⟨j, hj⟩ := reaches_le n hn hnN
  exact ⟨i, j, hi.trans hj.symm⟩

end ErdosSwarm.Erdos414Small
